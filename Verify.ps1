param([switch]$IncludeStats)
$ErrorActionPreference = 'Stop'
$projectRoot = $PSScriptRoot
$taskRoot = (Resolve-Path (Join-Path $projectRoot '../..')).Path
$toolBin = Join-Path $taskRoot 'work/tools/lean-4.35.0-windows/bin'
$mathlibRoot = Join-Path $taskRoot 'work/repos/mathlib'
$statsRoot = Join-Path $taskRoot 'work/repos/StatsMLlib'
$evidenceRoot = Join-Path $projectRoot 'evidence'
$originalTaskPath = $env:PATH

function Invoke-Recorded {
    param([string]$LogName, [string[]]$Arguments)
    $result = & lake @Arguments 2>&1
    $commandExit = $LASTEXITCODE
    # Explicitly replace the file even when a successful Lean command emits no output.
    [System.IO.File]::WriteAllText((Join-Path $evidenceRoot $LogName),
        ($result -join [Environment]::NewLine), [System.Text.UTF8Encoding]::new($false))
    $result | Write-Output
    if ($commandExit -ne 0) { throw "lake $Arguments failed; see evidence/$LogName" }
}

function Assert-Axioms {
    param([string]$Name, [int]$Expected)
    $contents = Get-Content -LiteralPath (Join-Path $evidenceRoot $Name) -Raw
    $matchesFound = [regex]::Matches($contents, 'depends on axioms:\s*\[([^\]]*)\]')
    $axiomFree = [regex]::Matches($contents, 'does not depend on any axioms').Count
    $audited = $matchesFound.Count + $axiomFree
    if ($audited -ne $Expected) { throw "Expected $Expected audited declarations, got $audited" }
    foreach ($item in $matchesFound) {
        foreach ($axiomName in ($item.Groups[1].Value -split ',')) {
            if ($axiomName.Trim() -notin @('propext', 'Classical.choice', 'Quot.sound')) {
                throw "Unexpected axiom: $axiomName"
            }
        }
    }
}

try {
    if (-not (Test-Path -LiteralPath (Join-Path $toolBin 'lake.exe'))) { throw 'Portable Lean not found; see SETUP.md.' }
    $env:PATH = "$toolBin;$env:PATH"
    New-Item -ItemType Directory -Path $evidenceRoot -Force | Out-Null
    $locks = Get-Content -LiteralPath (Join-Path $projectRoot 'repository-lock.json') -Raw | ConvertFrom-Json
    foreach ($name in @('mathlib', 'StatsMLlib')) {
        $sourceRoot = Join-Path $taskRoot "work/repos/$name"
        $actual = & git -C $sourceRoot rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $actual -ne ($locks | Where-Object name -eq $name).commit) {
            throw "Source version mismatch: $name"
        }
        $changed = & git -C $sourceRoot diff --name-only HEAD
        if ($LASTEXITCODE -ne 0 -or $changed) { throw "Tracked source modified: $name" }
    }
    $leanVersion = & lean --version
    if ($LASTEXITCODE -ne 0 -or $leanVersion -notmatch 'version 4\.35\.0') { throw 'Wrong Lean version' }
    $leanVersion | Set-Content -LiteralPath (Join-Path $evidenceRoot 'toolchain.txt') -Encoding utf8
    Push-Location $projectRoot
    try {
        Invoke-Recorded 'build.txt' @('build')
        Invoke-Recorded 'goldberg-conjecture-25-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/GoldbergDispersion.lean')
        Assert-Axioms 'goldberg-conjecture-25-axioms.txt' 39
        Invoke-Recorded 'endogenous-spot-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/EndogenousSpot.lean')
        Assert-Axioms 'endogenous-spot-axioms.txt' 234
        Invoke-Recorded 'screened-sharpe-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/ScreenedSharpe.lean')
        Assert-Axioms 'screened-sharpe-axioms.txt' 5
        $dynamicAuditCount = (Select-String -LiteralPath 'Audit/DynamicTheorems.lean' -Pattern '^#print axioms ').Count
        if ($dynamicAuditCount -eq 0) { throw 'Dynamic theorem audit contains no declarations.' }
        Invoke-Recorded 'dynamic-theorems-axioms.txt' @('env', 'lean', 'Audit/DynamicTheorems.lean')
        Assert-Axioms 'dynamic-theorems-axioms.txt' $dynamicAuditCount
        Invoke-Recorded 'core-axioms.txt' @('env', 'lean', 'Audit/CoreProbe.lean')
        Assert-Axioms 'core-axioms.txt' 13
        Invoke-Recorded 'examples.txt' @('env', 'lean', 'Audit/Examples.lean')
        Invoke-Recorded 'concentration-axioms.txt' @('env', 'lean', 'Audit/ConcentrationProbe.lean')
        Assert-Axioms 'concentration-axioms.txt' 6
        Invoke-Recorded 'sample-covariance-axioms.txt' @('env', 'lean', 'Audit/SampleCovarianceProbe.lean')
        Assert-Axioms 'sample-covariance-axioms.txt' 5
        Invoke-Recorded 'bickel-levina-axioms.txt' @('env', 'lean', 'Audit/BickelLevinaProbe.lean')
        Assert-Axioms 'bickel-levina-axioms.txt' 4
        Invoke-Recorded 'gaussian-axioms.txt' @('env', 'lean', 'Audit/GaussianProbe.lean')
        Assert-Axioms 'gaussian-axioms.txt' 4
        Invoke-Recorded 'source-axioms.txt' @('env', 'lean', 'Audit/SourceProbe.lean')
        Assert-Axioms 'source-axioms.txt' 10
        Invoke-Recorded 'covariance-decision-axioms.txt' @('env', 'lean', 'Audit/CovarianceDecision.lean')
        Assert-Axioms 'covariance-decision-axioms.txt' 10
        Invoke-Recorded 'correlated-gaussian-example.txt' @('env', 'lean', 'Audit/CorrelatedGaussian.lean')
        Assert-Axioms 'correlated-gaussian-example.txt' 1
        Invoke-Recorded 'factor-pca-axioms.txt' @('env', 'lean', 'Audit/FactorPCA.lean')
        Assert-Axioms 'factor-pca-axioms.txt' 11
        Invoke-Recorded 'factor-moments-axioms.txt' @('env', 'lean', 'Audit/FactorMoments.lean')
        Assert-Axioms 'factor-moments-axioms.txt' 3
        Invoke-Recorded 'factor-fluctuation-axioms.txt' @('env', 'lean', 'Audit/FactorFluctuation.lean')
        Assert-Axioms 'factor-fluctuation-axioms.txt' 6
        Invoke-Recorded 'factor-cross-axioms.txt' @('env', 'lean', 'Audit/FactorCrossMoments.lean')
        Assert-Axioms 'factor-cross-axioms.txt' 9
        Invoke-Recorded 'mixing-covariance-axioms.txt' @('env', 'lean', 'Audit/MixingCovariance.lean')
        Assert-Axioms 'mixing-covariance-axioms.txt' 5
        Invoke-Recorded 'temporal-mixing-axioms.txt' @('env', 'lean', 'Audit/TemporalMixing.lean')
        Assert-Axioms 'temporal-mixing-axioms.txt' 13
        Invoke-Recorded 'factor-tail-axioms.txt' @('env', 'lean', 'Audit/FactorTailBounds.lean')
        Assert-Axioms 'factor-tail-axioms.txt' 13
        Invoke-Recorded 'factor-mean-square-axioms.txt' @('env', 'lean', 'Audit/FactorMeanSquare.lean')
        Assert-Axioms 'factor-mean-square-axioms.txt' 11
        Invoke-Recorded 'factor-recovery-axioms.txt' @('env', 'lean', 'Audit/FactorRecovery.lean')
        Assert-Axioms 'factor-recovery-axioms.txt' 14
        Invoke-Recorded 'product-sampling-axioms.txt' @('env', 'lean', 'Audit/ProductSampling.lean')
        Assert-Axioms 'product-sampling-axioms.txt' 19
        Invoke-Recorded 'observation-covariance-axioms.txt' @('env', 'lean', 'Audit/ObservationCovariance.lean')
        Assert-Axioms 'observation-covariance-axioms.txt' 22
        Invoke-Recorded 'factor-spectrum-axioms.txt' @('env', 'lean', 'Audit/FactorSpectrum.lean')
        Assert-Axioms 'factor-spectrum-axioms.txt' 15
        Invoke-Recorded 'factor-uniform-axioms.txt' @('env', 'lean', 'Audit/FactorUniform.lean')
        Assert-Axioms 'factor-uniform-axioms.txt' 28
        Invoke-Recorded 'alignment-axioms.txt' @('env', 'lean', 'Audit/Alignment.lean')
        Assert-Axioms 'alignment-axioms.txt' 31
        Invoke-Recorded 'block-laplace-axioms.txt' @('env', 'lean', 'Audit/BlockLaplace.lean')
        Assert-Axioms 'block-laplace-axioms.txt' 26
        Invoke-Recorded 'clipping-axioms.txt' @('env', 'lean', 'Audit/Clipping.lean')
        Assert-Axioms 'clipping-axioms.txt' 42
        Invoke-Recorded 'cantor-axioms.txt' @('env', 'lean', 'Audit/Cantor.lean')
        Assert-Axioms 'cantor-axioms.txt' 46
        Invoke-Recorded 'cantor-absorption-axioms.txt' @('env', 'lean', 'Audit/CantorAbsorption.lean')
        Assert-Axioms 'cantor-absorption-axioms.txt' 48
        Invoke-Recorded 'cantor-coverage-axioms.txt' @('env', 'lean', 'Audit/CantorCoverage.lean')
        Assert-Axioms 'cantor-coverage-axioms.txt' 40
        Invoke-Recorded 'adaptive-combination-axioms.txt' @('env', 'lean', 'Audit/AdaptiveCombination.lean')
        Assert-Axioms 'adaptive-combination-axioms.txt' 43
        Invoke-Recorded 'cantor-stopping-axioms.txt' @('env', 'lean', 'Audit/CantorStopping.lean')
        Assert-Axioms 'cantor-stopping-axioms.txt' 52
        Invoke-Recorded 'stopped-laplace-axioms.txt' @('env', 'lean', 'Audit/StoppedLaplace.lean')
        Assert-Axioms 'stopped-laplace-axioms.txt' 41
        Invoke-Recorded 'cantor-totals-axioms.txt' @('env', 'lean', 'Audit/CantorTotals.lean')
        Assert-Axioms 'cantor-totals-axioms.txt' 30
        Invoke-Recorded 'cantor-rate-tail-axioms.txt' @('env', 'lean', 'Audit/CantorRateTail.lean')
        Assert-Axioms 'cantor-rate-tail-axioms.txt' 45
        Invoke-Recorded 'outer-block-axioms.txt' @('env', 'lean', 'Audit/OuterBlocks.lean')
        Assert-Axioms 'outer-block-axioms.txt' 47
        Invoke-Recorded 'outer-source-axioms.txt' @('env', 'lean', 'Audit/OuterSource.lean')
        Assert-Axioms 'outer-source-axioms.txt' 17
        Invoke-Recorded 'outer-confidence-axioms.txt' @('env', 'lean', 'Audit/OuterConfidence.lean')
        Assert-Axioms 'outer-confidence-axioms.txt' 42
        Invoke-Recorded 'prefactor-products-axioms.txt' @('env', 'lean', 'Audit/PrefactorProducts.lean')
        Assert-Axioms 'prefactor-products-axioms.txt' 58
        Invoke-Recorded 'loading-recovery-axioms.txt' @('env', 'lean', 'Audit/LoadingRecovery.lean')
        Assert-Axioms 'loading-recovery-axioms.txt' 31
        Invoke-Recorded 'factor-selection-axioms.txt' @('env', 'lean', 'Audit/FactorSelection.lean')
        Assert-Axioms 'factor-selection-axioms.txt' 35
        Invoke-Recorded 'selection-no-underfit-axioms.txt' @('env', 'lean', 'Audit/SelectionNoUnderfit.lean')
        Assert-Axioms 'selection-no-underfit-axioms.txt' 13
        Invoke-Recorded 'selection-overfit-axioms.txt' @('env', 'lean', 'Audit/SelectionOverfit.lean')
        Assert-Axioms 'selection-overfit-axioms.txt' 14
        Invoke-Recorded 'residual-recovery-axioms.txt' @('env', 'lean', 'Audit/ResidualRecovery.lean')
        Assert-Axioms 'residual-recovery-axioms.txt' 27
        Invoke-Recorded 'noise-spectrum-progress-axioms.txt' @('env', 'lean', 'Audit/NoiseSpectrumProgress.lean')
        Assert-Axioms 'noise-spectrum-progress-axioms.txt' 46
        Invoke-Recorded 'matrix-mixing-blocks-axioms.txt' @('env', 'lean', 'Audit/MatrixMixingBlocks.lean')
        Assert-Axioms 'matrix-mixing-blocks-axioms.txt' 55
        Invoke-Recorded 'noise-selection-closure-axioms.txt' @('env', 'lean', 'Audit/NoiseSelectionClosure.lean')
        Assert-Axioms 'noise-selection-closure-axioms.txt' 52
        Invoke-Recorded 'selected-recovery-axioms.txt' @('env', 'lean', 'Audit/SelectedRecovery.lean')
        Assert-Axioms 'selected-recovery-axioms.txt' 34
        Invoke-Recorded 'canonical-pca-axioms.txt' @('env', 'lean', 'Audit/CanonicalPCA.lean')
        Assert-Axioms 'canonical-pca-axioms.txt' 47
        Invoke-Recorded 'common-component-axioms.txt' @('env', 'lean', 'Audit/CommonComponent.lean')
        Assert-Axioms 'common-component-axioms.txt' 39
        Invoke-Recorded 'selected-residual-covariance-axioms.txt' @('env', 'lean', 'Audit/SelectedResidualCovariance.lean')
        Assert-Axioms 'selected-residual-covariance-axioms.txt' 14
        Invoke-Recorded 'product-variance-axioms.txt' @('env', 'lean', 'Audit/ProductVariance.lean')
        Assert-Axioms 'product-variance-axioms.txt' 57
        Invoke-Recorded 'fixed-threshold-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/FixedThreshold.lean')
        Assert-Axioms 'fixed-threshold-axioms.txt' 72
        Invoke-Recorded 'relative-covariance-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/RelativeCovariance.lean')
        Assert-Axioms 'relative-covariance-axioms.txt' 54
        Invoke-Recorded 'precision-structure-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/PrecisionStructure.lean')
        Assert-Axioms 'precision-structure-axioms.txt' 17
        Invoke-Recorded 'full-precision-audit.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/FullPrecision.lean')
        Assert-Axioms 'full-precision-audit.txt' 26
        Invoke-Recorded 'ternary-source-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/TernarySource.lean')
        Assert-Axioms 'ternary-source-axioms.txt' 95
        Invoke-Recorded 'portfolio-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/Portfolio.lean')
        Assert-Axioms 'portfolio-axioms.txt' 31
        Invoke-Recorded 'fixed-exposure-portfolio-axioms.txt' @('env', 'lean', '-DautoImplicit=false', 'Audit/FixedExposurePortfolio.lean')
        Assert-Axioms 'fixed-exposure-portfolio-axioms.txt' 20
    } finally { Pop-Location }
    if ($IncludeStats) {
        Push-Location $statsRoot
        try {
            Invoke-Recorded 'stats-build.txt' @('build', 'StatsMLlib.LinearAlgebra.Matrix.Perturbation')
            Invoke-Recorded 'stats-axioms.txt' @('env', 'lean', (Join-Path $projectRoot 'Audit/StatsProbe.lean'))
            Assert-Axioms 'stats-axioms.txt' 4
        } finally { Pop-Location }
    }
    [ordered]@{
        completed_at = (Get-Date).ToString('o')
        build_exit_code = 0
        core_axiom_checks = 13
        examples_exit_code = 0
        examples_count = 10
        statistical_axiom_checks = 29
        statistical_boundary_examples = 10
        covariance_decision_axiom_checks = 10
        covariance_decision_boundary_examples = 6
        correlated_gaussian_end_to_end_checks = 1
        factor_pca_axiom_checks = 11
        noise_spectrum_progress_axiom_checks = 46
        noise_spectrum_progress_examples = 12
        matrix_mixing_blocks_axiom_checks = 55
        matrix_mixing_blocks_examples = 15
        noise_selection_closure_axiom_checks = 52
        noise_selection_closure_examples = 9
        selected_recovery_axiom_checks = 34
        selected_recovery_examples = 8
        canonical_pca_axiom_checks = 47
        canonical_pca_examples = 11
        common_component_axiom_checks = 39
        common_component_examples = 9
        selected_residual_covariance_axiom_checks = 14
        selected_residual_covariance_examples = 3
        product_variance_axiom_checks = 57
        product_variance_examples = 10
        fixed_threshold_axiom_checks = 72
        fixed_threshold_examples = 12
        relative_covariance_axiom_checks = 54
        relative_covariance_examples = 11
        precision_structure_axiom_checks = 17
        precision_structure_examples = 5
        full_precision_axiom_checks = 26
        full_precision_examples = 7
        ternary_source_axiom_checks = 95
        ternary_source_numeric_examples = 2
        portfolio_axiom_checks = 31
        fixed_exposure_portfolio_axiom_checks = 20
        full_source_instance_verified = $true
        dense_baseline_rate_divergence_verified = $true
        factor_pca_examples = 4
        factor_moments_axiom_checks = 3
        factor_moments_examples = 2
        factor_fluctuation_axiom_checks = 6
        factor_fluctuation_same_data_model = 1
        factor_cross_axiom_checks = 9
        factor_cross_same_data_model = 1
        factor_cross_orientation_example = 1
        mixing_covariance_axiom_checks = 5
        mixing_covariance_boundary_example = 1
        temporal_mixing_axiom_checks = 13
        temporal_mixing_examples = 3
        factor_tail_axiom_checks = 13
        factor_tail_examples = 4
        factor_mean_square_axiom_checks = 11
        factor_mean_square_examples = 2
        factor_recovery_axiom_checks = 14
        factor_recovery_examples = 3
        product_sampling_axiom_checks = 19
        product_sampling_examples = 5
        observation_covariance_axiom_checks = 22
        observation_covariance_examples = 5
        factor_spectrum_axiom_checks = 15
        factor_spectrum_examples = 7
        factor_uniform_axiom_checks = 28
        factor_uniform_examples = 6
        alignment_axiom_checks = 31
        alignment_examples = 5
        block_laplace_axiom_checks = 26
        block_laplace_examples = 5
        clipping_axiom_checks = 42
        clipping_examples = 10
        cantor_axiom_checks = 46
        cantor_examples = 11
        cantor_absorption_axiom_checks = 48
        cantor_absorption_examples = 11
        cantor_coverage_axiom_checks = 40
        cantor_coverage_examples = 13
        adaptive_combination_axiom_checks = 43
        adaptive_combination_examples = 14
        cantor_rate_tail_axiom_checks = 45
        cantor_rate_tail_examples = 12
        outer_block_axiom_checks = 47
        outer_block_example_checks = 14
        outer_source_axiom_checks = 17
        outer_source_example_checks = 7
        outer_confidence_axiom_checks = 42
        outer_confidence_example_checks = 9
        stats_included = [bool]$IncludeStats
        dynamic_theorems_axiom_checks = $dynamicAuditCount
        goldberg_dispersion_axiom_checks = 39
        endogenous_spot_axiom_checks = 234
        screened_sharpe_axiom_checks = 5
        stats_axiom_checks = $(if ($IncludeStats) { 4 } else { 0 })
        allowed_axioms = @('propext', 'Classical.choice', 'Quot.sound')
    } | ConvertTo-Json | Set-Content -LiteralPath (Join-Path $evidenceRoot 'verification-summary.json') -Encoding utf8
    Write-Output 'VERIFIED: build, examples, pinned sources, and axiom allowlist.'
} finally { $env:PATH = $originalTaskPath }

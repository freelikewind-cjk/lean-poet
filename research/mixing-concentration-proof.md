# C.3 concentration: exact proof boundary

2026-11-11. The complete concentration inequality remains open. These modules
advance its dependent-block proof; they do not discharge POET C.3 or either
core milestone.

## Primary source and version

Merlevède–Peligrad–Rio, *A Bernstein type inequality and moderate deviations
for weakly dependent sequences*: arXiv first posted 2009-02-03; received
2009-01-29, revised 2010-05-07, online 2010-06-09, journal issue December 2011,
*Probability Theory and Related Fields* 151, 435–474.
[Preprint](https://arxiv.org/pdf/0902.0582),
[publisher metadata](https://link.springer.com/article/10.1007/s00440-010-0304-9).
The construction increment inspected Proposition 1, Step 1 and the first
part of Step 2 (PDF pp. 10–13). The absorption increment additionally checked
the statement on p.10 and Step 2 on pp.14–16, including (3.17)–(3.21) and
both parameter exponents. The adaptive-combination increment inspected
Proposition 2's decomposition and bounds (3.25)–(3.34), PDF pp.17–19,
and the dependence-free combination Lemma 3, PDF p.29. It has not audited the entire concentration
proof. The author's later PDF fetch timed out; no claim of final-version
formula-by-formula verification is made.

## Implemented, with kernel verification

`LaplaceBounds.lean` defines L_X(t)=E exp(tX) and its logarithm. Boundedness
implies integrability for every t. Centering gives L_X(t)≥1. If |X|≤M and
|t|M≤1, the logarithm is at most t² E X²; the actual second moment is retained.

`MixingLaplace.lean` proves, for X and Y measurable in the two sigma algebras,
|X|≤M and |Y|≤N,

`|L_(X+Y)(t) − L_X(t)L_Y(t)| ≤ 4 α t² M N exp(|t|(M+N))`.

For centered X,Y the same bound controls the difference between the joint
log-Laplace transform and the sum of the two marginal log-Laplace transforms.
The proof applies the bounded covariance theorem to exp(tX)−1 and exp(tY)−1,
so the correction has a genuine t² factor. This is a direct alpha-mixing
version, not a formalization of the paper's sharper tau-coupling coefficient
or its exact constants. The exponential envelope cannot be discarded.

For centered bounded X,Y with the same envelope M, changing variables costs
at most `|t| exp(|t|M) E|X−Y|` in log-Laplace transform. The clipping-specific
expectation bound is now derived below from the source tails.

`BlockLaplaceProcess.lean` constructs actual finite sums, derives their
measurability, centering, and size bounds, and proves stationary translation
of arbitrary measurable finite-coordinate observables. It transports both
single and joint block Laplace transforms to the time-zero cut. Therefore
the final block inequality uses the original anchored mixing coefficient;
it does not introduce an unproved all-time infinite-sigma-algebra invariance
assumption.

### Actual adaptive clipping and return to the original process

`Clipping` defines `realClip M x = max (-M) (min x M)` and subtracts the
clipped variable's own expectation. `ClippingTail` proves, for
`P(|X|>x) ≤ exp(-ct*x^rt)`, positive ct,rt and 0<N≤M,

`E|centeredClip M X − centeredClip N X| ≤ 4D exp(-ct*N^rt/2)`

where `D = tailL4Budget ct rt` is already derived from the same marginal
tails. The proof uses Holder and the L4 budget; it does not require symmetry
or independence. This constant and exponent differ from the paper's direct
`M*P(|X|>N)` comparison; no equality of the final constants is asserted.

`ClippingProcess` preserves finite-dimensional stationarity and proves that
clipping and deterministic centering do not increase alpha mixing. For any
injective selection of n integer time points, the centered clipped block
has second moment at most `n*V`, with
`V = sum' k, covarianceEnvelope D c r k`. This bound is independent of the
clipping level and the positions of the selected times. Cross covariances
are retained; independence is not inserted. This supplies the subset-variance
input appearing in Proposition 1, equation (3.5).

`CenteredLaplaceChange` subtracts the linear part of the exponential before
comparison. The linear expectation vanishes for centered X,Y, giving
`|log L_X(t)-log L_Y(t)| ≤ t² B exp(|t|B) E|X-Y|` when both are bounded by B.
The proof uses a derivative bound for exp(x)-x on [-|t|B,|t|B]; it is valid
for every real t, including arbitrarily small t.

`ClippedLaplace` gives the actual block change-of-level error
`t² (2nM) exp(2|t|nM) * n*4D exp(-ct*N^rt/2)` and the leaf bound `t^2*n*V`
when `2|t|nM≤1`. `ClippedBlockSplit` combines stationary separation at level
M and the two changes to level N. The separation cost remains
`4 exp(-c*gap^r) t^2 (2mM)(2nM) exp(2|t|(m+n)M)`.
This proves one recursive split for actual observations, not a construction
of the whole hierarchy or a bound on its accumulated cost.

`ClippingTransfer` returns a bound for the original centered observations:
with `b = 2D exp(-ct*M^rt/2)`, any selected n-point block S and its centered
clipped counterpart S_M satisfy

`P(|S|>z+n*b) ≤ P(|S_M|>z) + n exp(-ct*M^rt)`.

Both the centering bias and exceptional-event probability are derived.
Even when every observed value lies inside the clipping interval, the
centering bias is still necessary. No concentration bound for S_M is
silently assumed to have been proved.

### Constructed separated subsets and full recursive error sum

`CantorBlocks` constructs both children from a common leaf size, with the
specified number of discarded integer indices between them. The enumeration
is injective, lies in its declared span, and splits the actual process sum.
For depth d and leaf size b, the count is `2^d*b` and the span is
`2^d*b + sum_(j<d) 2^j*gap(j)`.

`CantorGapSchedule` makes the gap selection concrete. For `0≤q<1`, put
`rho=(1-q)/8` and

`G_j = rho*A*((q/2)^j + 2^(-d)),   gap(j)=floor(G_j)`.

The weighted gap mass is proved at most A/4. The leaf size is
`floor((A-gapMass)/2^d)`. If `4*2^d≤A`, the resulting finite set is contained
in `{0,...,A-1}` and retains at least A/2 points. The terminal rounding loss
is recorded exactly as `(A-gapMass) mod 2^d`, strictly less than `2^d`.
When the baseline `rho*A/2^d≥2`, every integer gap is at least `G_j/2`.
The gap targets and their floors are antitone.

This is a constant-factor alternative to the paper's parity-rounded,
max-based schedule, not a literal transcription of its constants. The sum
of the two nonnegative scales bounds their maximum above and below within
a factor two. `CantorSource` also proves that choosing
`q=2^(1-1/gamma)` for `0<gamma<1` gives `(q/2)^j=2^(-j/gamma)`.
The root and terminal parameter exponents are now proved below. The full
POET admissible rate still requires whole-sample assembly and depth selection.

`CantorLaplace` applies the clipped split at every node, then the variance
bound at the leaves. The accumulated error is proved equal to the finite
sum of level-j errors with weight `2^j`; it is not asserted negligible.
The leading variance term is `t^2*retainedCount*V`. A node uses the actual
time gap `gap(j)+1`, because gap(j) counts the discarded indices.

`CantorSource` constructs positive antitone clipping levels
`M_j=(1+G_j)^(r/rt)` and proves `M_j^rt=(1+G_j)^r`. Its endpoint combines
half-sample retention, range containment, and the actual recursive
log-Laplace bound under `2*|t|*leafSize*M_d≤1`.

`CantorSubsequence` proves the same recursive estimate after any strictly
increasing integer time map phi. It proves integer gaps cannot contract and
applies the original process's mixing and variance bounds at the mapped
indices. It does not assume that the selected subsequence remains stationary.
The subsequent finite-time and coverage modules below construct these
embeddings and the exact decomposition into extracted pieces and remainder.

### Absorbed tree errors and the explicit parameter interval

`CantorErrorAbsorption` first factors each error into its polynomial and
exponential parts. It proves that the sum of squared child counts, weighted
by the number of nodes at that level, is at most half the squared retained
count. This avoids multiplying a worst-case node error by the number of
nodes and does not introduce a depth factor into this bound.

For `a=r/rt`, `s=q/2`, `rho=(1-q)/8`, `L=rho*A/2^d`, define

`K=2^a*rho^(a-r)*max(1,2^(a-r))`,
`k=min(c*(1/2)^r/8, ct*s^r/8)`,
`J=2*(4*rho)^a`,
`E=min(ct*(1+L)^r/4, c*(L/2)^r/2)`.

`GeometricScaleControl` and `CantorWindow` retain the size at each level:
`n_j*2^j <= A` and `n_j*M_j <= K*A^(1+a-r)*G_j^r` when `s^(a-r)<=2`.
Both positive and negative `a-r` are covered. If `L>=2` and
`|t|*K*A^(1+a-r)<=k`, `CantorScheduleAbsorption` derives the level-change
and separation envelopes at every node; they are not separate assumptions.
Their remaining negative exponents are both at least E. Consequently

`accumulatedError <= 8*t^2*N^2*(M_0*D+M_0^2)*exp(-E)`

where N is the actual retained count and D the source L4 budget.
E is strictly positive for positive source constants and A. The polynomial
prefactor remains explicit: this does not yet absorb it into a universal
variance constant.

`CantorLeafWindow` derives the terminal envelope
`2*leafSize*M_d <= J*(A/2^d)^(1+a)`. Thus both required parameter conditions
follow from the positive interval

`|t| <= min((k/K)*A^(r-1-a), J^(-1)*(2^d/A)^(1+a))`.

Under `r=gamma*(1+a)`, `0<gamma<1`, and `q=2^(1-1/gamma)`, Lean proves
`s^(a-r)<=2`, `r-1-a=r*(gamma-1)/gamma`, and `1+a=r/gamma`.
`CantorAbsorbedLaplace` connects this interval to the actual clipped process,
yielding `log L <= t^2*N*V + accumulatedErrorBound`, together with the
half-sample set specification. A separate endpoint allows any strictly
increasing integer time map, without assuming subsequence stationarity.

### Finite-complement embeddings and exact iterative coverage

`FiniteTimeEmbedding` extends any strictly increasing finite enumeration
to a strictly increasing function Z -> Z. Below its first index and above
its last index the extension has unit integer increments. The empty set
uses the identity. For any finite set of original times, the sorted
enumeration, its image, every additive sum and all integer gap lower bounds
are preserved. This construction does not assert stationarity after deletion.

`FiniteCantorSelection` extracts the actual Cantor indices from the ordered
positions of an arbitrary finite time set. The image is a subset of those
original times, its cardinality is the constructed retained count, and the
complement has size at most floor(A/2) when the depth budget holds. Its
Laplace endpoint uses `finiteTimeEmbedding` in the already-proved mapped
bound, keeping all source stationarity/mixing assumptions on the original
process. The exact selected/complement sum decomposition is also proved.

`CantorCoverage` recursively defines remaining sets and extracted pieces
for an explicit depth schedule. The remaining sets are nested, pieces are
pairwise disjoint and disjoint from the terminal remainder, and the full
sum equals the sum over extracted pieces plus that remainder. If each of
the first k depth budgets holds, the remainder has size at most
`floor(originalCard/2^k)`. The sum identity itself needs no depth budget.
The terminal remainder is not silently discarded.

The audit checks an extension of [-7,3,20] at negative, interior and upper
boundary arguments, a squared sum of458, and the empty embedding. For the
256 actual times `3*n-7`, a depth schedule 3,1,0 gives remainder sizes
48,4,0 and hence exact three-piece coverage for every real-valued function.
All three budgets and pairwise disjointness are verified. This is a
combinatorial coverage example, not a common admissible Laplace parameter
or a full statistical source-model witness.

### Adaptive clipping differences and dependence-free combination

`FiniteClippingChange` defines the actual clipped finite sum and its
random difference Z between levels M and N, for 0<N<=M. It proves
measurability, centering, the envelope `|Z|<=4*n*M`, and the L1 bound
`E|Z|<=4*n*D*exp(-ct*N^rt/2)` from the original source tails. Comparing
the centered variable Z against zero gives

`log E exp(tZ) <= 16*t^2*n^2*M*D*exp(4*|t|*n*M-ct*N^rt/2)`.

Under `4*|t|*n*M<=ct*N^rt/4`, the right side is at most
`16*t^2*n^2*M*D*exp(-ct*N^rt/4)`. This controls the Laplace transform of
the actual random difference, not merely the difference of two logarithms.

`AdaptiveCantorDecomposition` includes all changes of clipping level on
the remaining sets. For levels M_j, extracted blocks Y_j, changes
`Z_j=S_(M_j)(R_(j+1))-S_(M_(j+1))(R_(j+1))`, and terminal T_k,
the identity is `S_(M_0)(S)=sum_(j<k)Y_j+sum_(j<k)Z_j+T_k`.
The last change is retained along with T_k; together they equal a terminal
sum at the preceding level, matching the alternative convention in the
paper's (3.29). A finite sum-type indexes every component. For nonnegative
antitone levels, all components have proved envelopes and zero means.

`WeightedLaplace` proves for any finite family of bounded centered random
variables and positive weights summing to one:

`log E exp(t*sum X_i) <= sum_i w_i*log E exp((t/w_i)*X_i)`.

It applies finite Jensen to normalized exponentials. There is no
independence hypothesis. `BernsteinCombination` chooses
`w_i=(sigma_i/S)*(1-|t|*C)+|t|*c_i`, where S=sum sigma_i and C=sum c_i.
If the individual bounds are `sigma_i^2*u^2/(1-|u|*c_i)`, their sum is
bounded by `S^2*t^2/(1-|t|*C)`. Positivity, weight sum, scaled parameter
windows and the exact rational algebra are proved. Zero c_i and negative
t are allowed; sigma_i must be strictly positive. This gives the shape
of MPR Lemma 3 for the bounded centered components used here, not its
most general unbounded, noncentered statement.

`AdaptiveCantorCombination` connects that combination to the actual
adaptive decomposition and converts restricted quadratic component bounds
to the Bernstein shape. Its component budgets remain explicit premises.
The following increments construct the actual stopping schedule and derive
all numerical component budgets from source conditions. These budgets are
now substituted into the combination. Their final analytic totals and the
original-source concentration theorem remain to be closed.

### Automatic stopping and actual adjacent scales

For a natural terminal scale B, `CantorDepthSelection` chooses the least d
with A <= B*2^d. If A>B, then d>0 and B/2 < A/2^d <= B.
For B>=8 the extraction budget follows; if rho*B>=4 then its gap baseline
is at least2. These are derived facts about the chosen depth, not per-stage
assumptions. The value B still must be chosen as a function of sample size
and the desired concentration parameter in the final analytic argument.

`CantorStoppingSchedule` recursively chooses each depth from the actual
remaining original-time set and stops at its first cardinality <=B.
Existence is proved, as is k <= the initial chosen depth, and
card(R_j) <= floor(A/2^j) for j<=k. `CantorAdaptiveScale` proves the lower
bound card(R_(j+1)) >= rho*card(R_j)/2 at each active stage: positive depth
leaves at least the root integer gap, with rounding explicitly paid.

Root gap targets lie between rho*A and 2*rho*A. Halving therefore makes
the actual root clipping levels decrease regardless of depth changes.
`StoppedCantorClipping` freezes the level after stopping and proves global
positivity, monotonicity and the exact adaptive decomposition. With a=r/rt
and n=card(R_(j+1)), it derives

`M_j <= (1+4*n)^a`, `M_(j+1)^rt >= (1+rho*n)^r`.

The terminal level is at most `(1+2*rho*B)^a`. This bounds each change using
its adjacent remainder rather than a potentially much larger initial level.

`StoppedCantorSource` derives the actual change block Z_j from source tails:
when `16*|t|*n*(1+4*n)^a <= ct*(1+rho*n)^r`,

`log E exp(t*Z_j) <= 16*t^2*n^2*(1+4*n)^a*D*exp(-ct*(1+rho*n)^r/4)`.

For the terminal block, source stationarity/mixing and tails give
`log E exp(t*T_k) <= t^2*card(R_k)*V` whenever
`|t|*B*2*(1+2*rho*B)^a <= 1`. These are actual blocks in the exact
decomposition. No independent-block premise or externally supplied error
rate is introduced. The next increment also derives the extracted-piece
budget, retaining its explicit polynomial remainder.

### Source-derived whole finite-block Laplace endpoint

`GeometricRemainderSums` proves, for every e>0, including the terminal index,
`sum_(j<=k) card(R_j)^e <= A^e/(1-2^(-e))`. Integer-division remainders are
handled before converting to real powers. Each change set also has size
strictly greater than rho*B/2, including the last one.

`CantorScaleBudgets` converts the chosen depth to explicit bounds using B:

`E_B = min(ct*(1+rho*B/2)^r/4, c*(rho*B/4)^r/2)`,

`T(A,B) = min((kappa/K)*A^(r-1-r/rt), J^-1*(B^-1)^(1+r/rt))`.

Both are positive for positive source constants and A,B. It proves the
actual decay exponent is at least E_B and the actual parameter window is
at least T(A,B). Here kappa,K,J are the existing proved window constants.

`CantorPieceBudget` derives the selected block bound from stationarity,
tails and mixing. Let U(A)=(1+2*rho*A)^(r/rt). Its numerical quadratic
budget is

`v_Y(A,B) = A*V + 8*A^2*(U(A)*D+U(A)^2)*exp(-E_B)`.

The correction budget is the previously proved
`v_Z(n)=16*n^2*(1+4*n)^(r/rt)*D*exp(-ct*(1+rho*n)^r/4)` and the terminal
budget is `v_T=n_terminal*V`. The associated scale constants are
`c_Y=T(A_j,B)^-1`,
`c_Z=16*n*(1+4*n)^(r/rt)/(ct*(1+rho*n)^r)`, and
`c_T=2*B*U(B)`. These are definitions from actual cardinalities and source
constants, not supplied error estimates.

`StoppedCantorBudgets` defines sigma_i=sqrt(v_i+epsilon_i), with epsilon
equal to 2^(-j) for each Y/Z index and1 for the terminal index. This handles
degenerate zero variance. `CantorAmplitudeSums` proves the extra total
amplitude is at most `1+2/(1-1/sqrt(2))`, independently of the number of
stages. It does not add one unit per stage.

`StoppedCantorLaplace` now derives from the original source assumptions:

`log E exp(t*S_M) <= (sum sigma)^2*t^2/(1-|t|*sum c)`

for `|t|*sum c<1`, where S_M is the complete actual centered clipped sum on
the original finite set. No component Laplace premise remains in this
endpoint. The geometric condition on q is numeric and is supplied by the
previously proved harmonic-ratio theorem for the intended q. The sums
sigma and c have not yet been bounded at the target final analytic rate;
the result is not the outer concentration theorem or POET C.3.

## Explicit scale and amplitude totals now proved

Write a=r/rt, m=1+a, p=m-r and G(e)=1-2^(-e). The harmonic source
relation r=gamma*(1+a), gamma<1, implies p>0. `CantorPolynomialBudgets`
proves the local scale bounds with

`P=K/kappa`, `Z=16*5^a/(ct*rho^r)`, `T=2*(1+2*rho)^a`:

`c_Y(A_j) <= P*A_j^p + J*B^m`,
`c_Z(n) <= Z*n^p`, `c_T <= T*B^m`.

`CantorScaleTotals` then proves the entire scale sum is at most

`C(A,B,k)=(P+Z)*A^p/G(p)+(k*J+T)*B^m`.

The geometric sum includes all corrections and the terminal set; the
remaining factor k multiplies only the common leaf-scale term.

For amplitudes, define
`CY=sqrt(8)*sqrt(D+1)*(1+2*rho)^a`,
`CZ=4*sqrt(D)*5^(a/2)`, `F_B=ct*(rho^2*B/2)^r/8` and
`R0=1+2/G(1/2)`. `CantorVarianceEnvelopes` bounds the actual square roots,
keeping exponential decay instead of discarding it. `CantorAmplitudeTotals`
proves the full amplitude sum is at most

`S(A,B)=sqrt(V)*A^(1/2)/G(1/2)`
`       +CY*exp(-E_B/2)*A^m/G(m)`
`       +CZ*exp(-F_B)*A^(1+a/2)/G(1+a/2)+R0`.

The principal variance term combines selected and terminal pieces in the
same geometric sum. The change-block decay lower bound includes the final
change, using its proved size greater than rho*B/2.

`QuantitativeCantorLaplace` substitutes these two bounds into the actual
source-derived whole-block estimate, paying the denominator monotonicity:

`log E exp(t*S_M) <= S(A,B)^2*t^2/(1-|t|*C(A,B,k))`

whenever `|t|*C(A,B,k)<1`. No sums over latent component budgets remain.
The logarithmic choice below now bounds these finite-block totals by fixed
source-parameter constants. The outer assembly remains open.

## Logarithmic choice and original finite-block probability tail

For A>=1 set H=1+log A, B0=8+ceil(4/rho),
deltaY=min(ct*(rho/2)^r/8,c*(rho/4)^r/4),
deltaZ=ct*(rho^2/2)^r/8 and n=1+a/2. Both deltas are positive.
Choose L=max(1,m/deltaY,n/deltaZ) and the natural number
`B(A)=B0+ceil((L*H)^(1/r))`.

`CantorLogarithmicScale` proves B>=8, rho*B>=4,
`L*H<=B^r`, and `B<=(B0+2)*(L*H)^(1/r)`, keeping both
ceiling losses. Minimality of the selected depth gives
`k<=log A/log 2+1<=(1+1/log 2)*H`. The log-to-power comparison
`H^b<=(1+1/(p/b))^b*A^p` holds for every b,p>0 and A>=1;
there is no unspecified eventual threshold.

`CantorLogDecay` proves E_B/2>=deltaY*B^r and F_B=deltaZ*B^r,
so `exp(-E_B/2)*A^m<=1` and `exp(-F_B)*A^n<=1`.
`CantorLogRates` consequently proves
`S(A,B(A))<=Ksigma*sqrt(A)` and `C(A,B(A),k)<=Kc*A^p`, where

`Ksigma=sqrt(V)/G(1/2)+CY/G(m)+CZ/G(n)+R0`,

`Kc=(P+Z)/G(p)+(d*J+T)*(B0+2)^m*L^(m/r)*(1+1/(p/b))^b`,
with d=1+1/log 2 and b=1+m/r. All constants are independent of A.
These explicit constants are not claimed equal to MPR's printed constants.

`BernsteinTail` chooses t=x/(2V+Cx), proves |t|C<1 (including C=0),
and proves the two-sided tail from the bounded-variable log-Laplace bound.
`CantorRateTail.stoppedCantor_original_rate_tail` composes the actual source
result, the rate constants and the original-observation transfer. With
`E0=ct*(1+rho*A)^r` and `bias=2*A*D*exp(-E0/2)`, it gives for x>0

`P(|sum_s X|>x+bias) <= 2*exp(-x^2/(4*Ksigma^2*A+2*Kc*A^p*x))
                       +A*exp(-E0)`.

The result concerns the actual arbitrary finite set s of original integer
times, |s|=A>=1, under the primitive stationary/mixing/tail assumptions and
zero means. No independence or estimator error is supplied. The clipping
bias is retained; the tail event is strict. The prefactor-one source tail
assumption is unchanged. This finite-block tail is not POET C.3: in general
the A^p term is too large to provide the required high-dimensional Gaussian
regime without the outer assembly.

## Direct-alpha outer comparison and odd/even assembly

The outer route now avoids independent-copy existence machinery. For a
finite label J with K possible values and a past-measurable U, split
`{U+v(J)>=x}` over J=j. Each joint event differs from its product probability
by at most alpha. Summing costs K*alpha. If the prior tail of U is bounded by
`exp(-t*y)*P+E` at every y, the new bound is
`exp(-t*x)*P*L_J(t)+E+K*alpha`, since label probabilities sum to one.
`FinitePartitionMixing` proves this step; `FinitePartitionTails` iterates it.
The error E is not multiplied by an exponential-moment supremum.

`BoundedQuantization` constructs the actual measurable labels:
`J(y)=min(floor((y+H)/epsilon),ceil(2H/epsilon))`, with
`K=ceil(2H/epsilon)+1` and grid value `epsilon*J-H`.
For |y|<=H, rounding is downward by strictly less than epsilon. Capping
outside [-H,H] makes the alphabet finite on the entire state space.
K<=2H/epsilon+2. For t>=0 the rounded variable's Laplace transform is at
most the original transform; n blocks cost only n*epsilon in the threshold.

`QuantizedBlockTail` derives, from actual block measurability and alpha
budgets a_i, centered bounded blocks with log-Laplace budgets
`log L_i(t)<=v_i*t^2/(1-|t|*C)`:

`P(|sum_i Y_i|>=x+n*epsilon)
 <=2*exp(-x^2/(4*sum_i v_i+2*C*x))+2*K*sum_i a_i`.

`StationaryMixingShift` adapts the path-law/alpha shift proof from the pinned
StatLean commit e436d8a184421c2a0ed8db0b2688c6cd26a7f5a2 (Apache-2.0).
It derives all-anchor mixing from finite-dimensional strict stationarity;
this is explicitly reused upstream mathematics, not a new-firstness claim.
`SeparatedProcessBlocks` applies the result to the original process at
indices `2*j*A+offset+k`, 0<=k<A, separated by A unused times. Past/future
measurability, anchored alpha transport, and equality of all marginal block
transforms to the canonical block are proved. Taking epsilon=x/(2*n) removes
the grid parameter and gives

`P(|sum_j block_j|>=x)
 <=2*exp(-x^2/(16*n*V+4*C*x))
   +(8*n^2*A*M/x+4*n)*exp(-c*A^r)`.

Here |X_z|<=M, EX_z=0, n>=1, A>=1, and the canonical length-A block has
the stated log-Laplace budget V,C. `OuterBlockAssembly` proves exact
odd/even coverage of 2*n*A times. For N>=2A, n=floor(N/(2A)) and
R=N mod (2A), it retains all R remaining observations and proves

`P(|sum_(k<N) X_k|>=2*x+R*M)
 <=4*exp(-x^2/(16*n*V+4*C*x))
   +(16*n^2*A*M/x+8*n)*exp(-c*A^r)`.

This closes the outer **bounded-process assembly under a single-block
Laplace premise**. `OuterSourceLaplace` now discharges that premise using
the earlier source-derived Cantor rate on the canonical set {0,...,A-1}.
Its actual initial level M_A is shared by every outer block and satisfies
`(1+rho*A)^r <= M_A^rt` and `M_A <= (1+2*rho*A)^(r/rt)`.
The canonical finite-set sum is proved equal to the actual process block.
The scale coefficient's nonnegativity and the enlarged Laplace window are
derived, rather than assumed.

`OuterSourceTail` proves, for every positive A and N>=2A, n=floor(N/(2A)),
R=N mod(2A), V_A=Ksigma^2*A, C_A=Kc*A^(1+r/rt-r), x>0:

`P(|sum_(k<N) X_k| > 2*x + 2*R*M_A
                          + 2*N*D*exp(-ct*M_A^rt/2))
 <=4*exp(-x^2/(16*n*V_A+4*C_A*x))
   +(32*n^2*A*M_A/x+8*n)*exp(-c*A^r)
   +N*exp(-ct*M_A^rt)`.

This uses only the original process's strict stationarity, coordinate
measurability, centeredness, prefactor-one stretched-exponential tails,
positive-lag alpha-mixing decay, and the explicit numerical parameter
conditions q in (0,1), (q/2)^(r/rt-r)<=2 and 1+r/rt-r>0.
No block-Laplace or estimator-error bound is a premise. The original
unbounded sum, all terminal observations and the strict tail event are
retained. The logarithmic block choice and its scalar-source growth range
are now proved below. The product-tail-prefactor bridge remains open;
neither core milestone is complete.

### Chosen outer blocks and Gaussian-scale confidence

`OuterSourceEnvelope` eliminates the actual clipping schedule, block count
and remainder from the bound. Put a=r/rt, m=1+a, p=m-r, rho=(1-q)/8,
K=(1+2*rho)^a and d=ct*rho^r. For all positive A and N>=2A, the threshold
is bounded by `2*x+4*K*A^m+2*N*D*exp(-d*A^r/2)`, and the probability by

`4*exp(-x^2/(8*Ksigma^2*N+4*Kc*A^p*x))
 +(32*K*N^2*A^m/x+8*N)*exp(-c*A^r)+N*exp(-d*A^r)`.

`OuterBlockChoice` takes L=max(1,4/c,2/d), H=y+log N and the actual integer
A=ceil((L*H)^(1/r)), for N>=1 and y>=1. It proves positivity, LH<=A^r,
A<=2(LH)^(1/r), and simultaneously absorbs N^3*exp(-c*A^r),
N*exp(-d*A^r/2) and N*exp(-d*A^r) by exp(-y).

Under the numerical gate 2*A^m<=sqrt N, `OuterGaussianWindow` derives
N>=2A, A^p*sqrt(N*y)<=N and all remainder/bias comparisons.
`OuterConfidenceTail` therefore proves for the original scalar process

`P(|sum_(k<N) X_k| > (2+4*K+2*D)*sqrt N*sqrt y)
 <=4*exp(-y/(8*Ksigma^2+4*Kc))+(32*K+9)*exp(-y)`.

The constants are independent of N and y; the leading radius has no extra
log N factor. Log N only enters the block selection and its gate.

`OuterBlockAsymptotic` proves that the gate holds eventually if N tends to
infinity, y>=1 eventually, y=o(N^beta), beta>0 and 2*m*beta<r. It handles
the actual ceil construction, not an unrounded surrogate. Rechecking POET
Assumptions 3.2--3.3 and Theorem3.1 (local original PDF pages14--15) gives
gamma=(3/ru+1.5/rf+1/rm+1)^(-1), including the final +1.
For the conservative candidate tail exponent rt=(4/ru+4/rf+1)^(-1), Lean
proves 2*(1+rm/rt)*(gamma/6)<rm for every positive ru,rf,rm, as well as
the Cantor parameter conditions with q=1/2. `PoetGrowthConcentration`
substitutes these comparisons and gives the scalar confidence theorem
eventually under y=o(N^(gamma/6)), for varying probability spaces.

**Boundary:** this last endpoint still assumes a prefactor-one scalar tail
at rt. The name of the candidate product exponent does not prove that
centered coordinate products have that tail. POET Lemma C.2 (original PDF
page43) explicitly produces exp(1-(s/b)^r), so this missing prefactor bridge
is substantive. The scalar growth comparison does not complete C.3.

## Required next proof work

1. Extend the tail interface to the multiplicative prefactors generated by
   products and centering. A prefactor greater than one cannot be silently
   removed by rescaling the exponent coefficient for all positive thresholds.
2. Apply to centered products of factor/residual coordinates and fourth
   products, derive the union bounds over p or p² entries, then close the
   loading and residual recovery statements. The iid Bernstein theorem and
   a fixed moment bound cannot replace these steps.

Source check on 2026-11-10: MPR v1 Section3.2, PDF pages20–22,
equations(3.38)–(3.40), uses another odd/even block assembly after
Proposition2, with independent coupled block copies and a paid coupling
error. A Proposition2-shaped Laplace estimate on one length-A block must
not be called the full original concentration theorem. Our direct-alpha
route now has a source-derived outer bound and the scalar growth comparison.
The product-tail-prefactor bridge still prevents claiming the POET result. The
source's independent copies cannot be imported as an assumption. See
[original preprint](https://arxiv.org/pdf/0902.0582), Section3.2.

## Nontrivial regression evidence

Two blocks sharing one symmetric sign variable have Laplace factorization
error 9/16 at t=log 2. The audit proves that exact value and instantiates the
stationary block bound at times 10 and 15 with a nonzero alpha budget. This
stationary process is not mixing at infinity and is not presented as a full
POET source model. The other checks cover the variance-sensitive leaf bound,
comparison with the zero variable, and an empty block.

The clipping audit uses X=-1 with probability 3/4 and X=3 with probability
1/4: EX=0 but E clip_1(X)=-1/2. It checks recentering, variance 3/4, level
change L1 loss 3/4 and the need for the centering-bias term even at X=-1.
The perfectly correlated pair X,2X has summed covariance 27 (not the sum
15 of diagonal variances). Further checks use the nonconsecutive indices
[-7,3,20], zero clipping and an empty block. This discrete regression law
is not a witness for the original all-positive-threshold exponential tails.
The same asymmetric centered clipped variable also checks the strengthened
log-Laplace comparison against zero for every t, with bound
`(9/8)t² exp(3|t|/2)`.
See `evidence/clipping-verification.json` for exact validation scope.

The Cantor regression audit checks nonuniform gaps with exact indices
`[0,1,3,4,8,9,11,12]`; the process `X_s(w)=s*w+1` sums to `48*w+8` there.
Under the irregular time map `phi(n)=n+floor(n/2)`, it sums to `70*w+8`.
For A=256,d=3,q=1/2, the gap mass is42, leaf size26, count208 and span250.
For A=257, the terminal remainder is7. These arithmetic models test the
enumeration, rounding and time changes, not the statistical source model.
Zero leaves, an insufficient depth budget and gamma=1/2 are also checked.

The absorption audit checks squared child mass 252 for leaf size3 and depth3,
both signs of the scale exponent, and the nonzero parameter t=1/16384 for
q=1/2, c=r=ct=rt=1, A=256 and d=3. The admissible upper endpoint is exactly
1/16384, E=1/2, and M_j=3+16*(1/4)^j. It instantiates every node envelope,
the leaf condition and the accumulated-error endpoint at this t. Zero depth
and positivity of the harmonic admissible interval are also checked. These
are arithmetic/boundary tests, not a full statistical source witness.

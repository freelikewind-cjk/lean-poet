"""Recompute the seven-parameter asymptotic covariances using exact fractions."""

from fractions import Fraction as F


def kronecker(left, right):
    return [
        [entry * other for entry in left_row for other in right_row]
        for left_row in left
        for right_row in right
    ]


def transpose(matrix):
    return list(zip(*matrix))


def multiply(left, right):
    return [
        [sum(a * b for a, b in zip(row, column)) for column in transpose(right)]
        for row in left
    ]


def inverse(matrix):
    size = len(matrix)
    augmented = [
        list(row) + [F(i == j) for j in range(size)]
        for i, row in enumerate(matrix)
    ]
    for i in range(size):
        pivot = next(j for j in range(i, size) if augmented[j][i])
        augmented[i], augmented[pivot] = augmented[pivot], augmented[i]
        diagonal = augmented[i][i]
        augmented[i] = [value / diagonal for value in augmented[i]]
        for j, row in enumerate(augmented):
            if i != j:
                augmented[j] = [
                    value - row[i] * pivot_value
                    for value, pivot_value in zip(row, augmented[i])
                ]
    return [row[size:] for row in augmented]


def gram(derivatives, input_variances, output_weights):
    positions = range(len(input_variances))
    return [
        [
            sum(
                first[i][j] * second[i][j] * output_weights[i] * input_variances[j]
                for i in positions
                for j in positions
            )
            for second in derivatives
        ]
        for first in derivatives
    ]


def asymptotic_covariances(innovation_variances):
    a1 = [[F(3, 5), F(0)], [F(0), F(4, 5)]]
    a2 = [[F(1), F(0)], [F(0), F(1, 4)]]
    diagonal_tangent = [[-a1[1][1], F(0)], [F(0), a1[0][0]]]
    e11 = [[F(1), F(0)], [F(0), F(0)]]
    e12 = [[F(0), F(1)], [F(0), F(0)]]
    e21 = transpose(e12)
    e22 = [[F(0), F(0)], [F(0), F(1)]]
    derivatives = [
        kronecker(a2, direction) for direction in (e12, e21, diagonal_tangent)
    ] + [kronecker(direction, a1) for direction in (e11, e12, e21, e22)]

    # Both this diagonal and the innovation variances use column-major order.
    transition = kronecker(a2, a1)
    autoregression = [row[i] for i, row in enumerate(transition)]
    factor_variances = [
        variance / (1 - rho**2)
        for variance, rho in zip(innovation_variances, autoregression)
    ]
    predictor_variances = [
        rho**2 * variance for rho, variance in zip(autoregression, factor_variances)
    ]

    covariances = []
    for input_variances in (factor_variances, predictor_variances):
        hessian = gram(derivatives, input_variances, [F(1)] * 4)
        score_covariance = gram(derivatives, input_variances, innovation_variances)
        # Coordinate 0 is A1[1,2] and coordinate 4 is A2[1,2] in one-based notation.
        for coordinate in (0, 4):
            assert all(
                value == 0 for j, value in enumerate(hessian[coordinate]) if j != coordinate
            )
        jacobian_inverse = inverse(hessian)
        covariances.append(multiply(multiply(jacobian_inverse, score_covariance), jacobian_inverse))
    return covariances


def main():
    lse, l2e = asymptotic_covariances([F(1), F(9, 25), F(10), F(384, 25)])
    assert lse[0][0] == F(11, 4)
    assert l2e[0][0] == F(650, 289)
    assert l2e[0][0] - lse[0][0] == F(-579, 1156)
    assert l2e[4][4] > lse[4][4]
    for index, name in ((0, 'A1[1,2]'), (4, 'A2[1,2]')):
        first, second = lse[index][index], l2e[index][index]
        print(f'{name}: LSE={first}, L2E={second}, L2E-LSE={second - first}')

    boundary = F(437, 63)
    for variance, expected_sign in ((boundary - 1, 1), (boundary, 0), (boundary + 1, -1)):
        lse, l2e = asymptotic_covariances([F(1), F(9, 25), variance, F(384, 25)])
        gap = l2e[0][0] - lse[0][0]
        assert gap == F(189, 1156) * (boundary - variance)
        assert (gap > 0) - (gap < 0) == expected_sign
    print(f'A1[1,2] sign changes at s12/s11={boundary}')

    lse, l2e = asymptotic_covariances([F(9, 25), F(9, 25), F(384, 25), F(384, 25)])
    assert lse[0][0] == F(393, 100)
    assert l2e[0][0] == F(528, 289)
    assert l2e[0][0] < lse[0][0] and l2e[4][4] > lse[4][4]
    print(f'Separable covariance: A1[1,2] LSE={lse[0][0]}, L2E={l2e[0][0]}')


if __name__ == '__main__':
    main()

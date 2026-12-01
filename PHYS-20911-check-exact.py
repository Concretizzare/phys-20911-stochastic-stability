"""Rational checks for PHYS-20911. The analytic proofs are in the manuscript."""
from fractions import Fraction


def check_discrete():
    a, sigma = Fraction(2), Fraction(3, 2)
    assert 0 < 2 * (a - 1) < sigma**2
    assert (a + sigma, a - sigma) == (Fraction(7, 2), Fraction(1, 2))
    assert (a + sigma) * (a - sigma) == Fraction(7, 4) > 1

    a, sigma = Fraction(10), Fraction(5)
    assert 0 < 2 * (a - 1) < sigma**2
    log_five_lower_bound = 2 * (sigma - 1) / (sigma + 1)
    assert log_five_lower_bound - 1 == Fraction(1, 3)
    # Unit-step Euler coefficients correspond to continuous drift a - 1.
    assert (a - 1) - sigma**2 / 2 == -Fraction(7, 2)


def check_renewal():
    b, eta = Fraction(3, 4), Fraction(1, 8)
    assert 1 - eta - b / (1 - eta) == Fraction(1, 56) > 0
    laplace_argument, discount = Fraction(1, 4), Fraction(1, 64)
    inverse_transform_upper = 1 + laplace_argument - b * (1 - laplace_argument)
    assert inverse_transform_upper == Fraction(11, 16)
    assert 2 * laplace_argument / inverse_transform_upper**2 == Fraction(128, 121) > 1
    assert (2 * laplace_argument - discount) / inverse_transform_upper**2 == Fraction(124, 121) > 1


def check_block_proof():
    assert 4 * (1 + Fraction(1, 2) + Fraction(1, 4)) - 1 == 6
    assert 1 / (1 + Fraction(1, 32)) == Fraction(32, 33)
    d = Fraction(6, 2**11)
    assert d == Fraction(3, 1024)
    endpoint = Fraction(32, 33) + 8 * d
    block = Fraction(6, 8) + d
    assert endpoint == Fraction(4195, 4224) < Fraction(255, 256)
    assert block == Fraction(771, 1024) < Fraction(255, 256)

    # Exact certificate at a nonzero delay below the previous noise threshold.
    a, q, h = Fraction(1), Fraction(3), Fraction(1, 3)
    b, p = Fraction(1, 2**52), Fraction(1, 4)
    assert 0 < 2 * a < q < 8 * a
    assert q * h == 1  # m = 1 and Delta = h.
    exponent = p * (a - (1 - p) * q / 2) * h
    assert exponent == -Fraction(1, 96)
    feedback_root_upper = Fraction(1, 2**13)
    assert b * h < feedback_root_upper**4
    criterion_upper_bound = 1 / (1 - exponent) + 48 * feedback_root_upper
    assert criterion_upper_bound == Fraction(96, 97) + Fraction(3, 512) < 1


def check_mackey_nechaeva_counterexample():
    delay, delayed_drift = 65, Fraction(2, 5)
    assert delayed_drift < Fraction(1, 2)
    pi_upper = Fraction(22, 7)
    assert Fraction(5, 16) * pi_upper < Fraction(127, 128)**2
    assert 20 * pi_upper < 8**2
    assert Fraction(delay - 1, 8) == 8
    assert 1 + 1 + Fraction(1, 2) + Fraction(1, 6) == Fraction(8, 3)
    assert Fraction(8, 3)**8 > 2048
    assert Fraction(127, 128) + Fraction(8, 2048) == Fraction(255, 256)


if __name__ == "__main__":
    check_discrete()
    check_renewal()
    check_block_proof()
    check_mackey_nechaeva_counterexample()
    print("PASS: rational checks for the three sections and the 1994 counterexample")

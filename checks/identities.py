"""Exact recomputation for paper.tex. Run with Python 3 and SymPy.

The two time directions are checked by differentiation in signed radial
coordinates. All limits below concern explicit scalar expressions. No finite
calculation here certifies a claim about the set of all measurable inputs.
"""
import sympy as sp

rat = sp.Rational
r, t, a, T, L = sp.symbols("r t a T L", positive=True)
x, y, h, u = sp.symbols("x y h u", real=True)


def equal(left, right=0):
    difference = sp.simplify(left - right)
    if difference != 0:
        raise AssertionError(f"Residual {difference}")


def square_cost(speed, position, value, slope):
    # Expand in the state variables before taking either endpoint in u.
    return (4 * position**2 * slope**2
            + (10 - 6 * speed) * position * slope * value
            + (17 - 15 * speed) * value**2 / 2)


def loops():
    """Recover both gains, the turn and a terminal control from boundary data."""
    eta, b, beta, delta = sp.symbols("eta b beta delta", positive=True)
    g = sp.Function("g")(t)
    X = b * sp.exp(L * t)
    Y = g / sp.sqrt(X)
    dX = X.diff(t)
    H = Y.diff(t) / dX
    equal(2 * X * H + Y, 2 * g.diff(t) / (L * sp.sqrt(X)))
    equal(sp.simplify(H.diff(t) / dX * X**rat(5, 2)),
          3 * g / 4 - 2 * g.diff(t) / L + g.diff(t, 2) / L**2)
    equal(square_cost(1, X, Y, H) * dX, 4 * g.diff(t)**2 / L)
    ramp = t**2 / (2*eta*(1-eta))
    acceleration = (H.diff(t) / dX).subs(g, ramp).doit()
    equal(acceleration.subs(t, 0), b**(-rat(5, 2)) / (eta*(1-eta)*L**2))
    for j, expected in [(1, 1 - eta), (2, 1 - 4 * eta / 3)]:
        equal(2 * sp.integrate((t / eta)**j, (t, 0, eta)) + 1 - 2 * eta, expected)

    # X decreases at unit speed on return. Match y at X=a.
    y_return = beta * a**(-rat(5, 2)) * r**2
    h_return = -y_return.diff(r)
    equal(square_cost(-1, r, y_return, h_return))
    equal(-h_return.diff(r), 2 * beta / a**rat(5, 2))
    equal(y_return.subs(r, a), beta / sp.sqrt(a))
    equal(h_return.subs(r, a), -2 * beta / a**rat(3, 2))
    gain_out = sp.integrate(r**2 * (beta / sp.sqrt(r))**2, (r, 0, a))
    gain_back = sp.integrate(r**2 * y_return**2, (r, 0, a))
    gain = sp.simplify((gain_out + gain_back) / (beta**2 * a**2))
    equal(gain_out / (beta**2 * a**2), rat(1, 2))
    equal(gain_back / (beta**2 * a**2), rat(1, 7))

    c0, c1, c2 = sp.symbols("c0 c1 c2")
    p = c0 + c1 * t + c2 * t**2
    turn_data = [p.subs(t, 0) + rat(1, 2), p.subs(t, 1) + 2,
                 sp.integrate(p, (t, 0, 1))]
    p = p.subs(sp.solve(turn_data, (c0, c1, c2), dict=True)[0])
    equal(p.diff(t), 6 - 15 * t)
    equal(p.subs(t, rat(2, 5)), rat(7, 10))
    equal((2 * 2 + 4 * 3)**2 * 9 * beta**3 / a**rat(5, 2),
          2304 * beta**3 / a**rat(5, 2))

    # Integrate the steering acceleration twice, including the endpoint moment.
    y_goal, h_goal = sp.symbols("y_goal h_goal")
    s = t / delta
    polynomial = (3*s**2 - 2*s**3) * y_goal + delta * (s**3 - s**2) * h_goal
    v = polynomial.diff(t, 2)
    equal(sp.integrate(v, (t, 0, delta)), h_goal)
    equal(sp.integrate((delta - t)*v, (t, 0, delta)), y_goal)
    bump = t**2 * (a - t)**2
    equal(sp.integrate(square_cost(0, 0, bump, bump.diff(t)), (t, 0, a)),
          rat(17, 1260) * a**9)
    print(f"Section 2: matched return and turn, terminal moments, gain {gain}.")
    return gain


def peak_bound():
    """Check the exact residual on either side of the spatial cutoff."""
    delta = sp.Symbol("delta", positive=True)
    k = sp.Symbol("k", positive=True, integer=True)
    # A trajectory without the return condition has polynomial negative height.
    equal(square_cost(-1, -t, t**2/2, t))
    equal(-sp.integrate((-t)**2 * (t**2/2)**2, (t, 0, T)), -T**7/28)
    equal(square_cost(u, x, y, h),
          ((1+u)*(2*x*h+y)**2 + (1-u)*(2*x*h+4*y)**2)/2)
    for inside in (False, True):
        w = -rat(1, 2) if inside else -1 / (2 + sp.log(r / delta))
        D = r * sp.diff(w, r)
        equal(D, 0 if inside else w**2)
        for sign in (1, -1):
            X = sign * r
            P = X * w * y**2
            for speed, j in ((1, 1), (-1, 4)):
                q = 2 * X * h + j * y
                rate = sign * speed * P.diff(r) + h * P.diff(y)
                residual = square_cost(speed, X, y, h) + rate - w**2 * y**2/2
                squares = ((q + w*y)**2 + q**2)/2
                if speed < 0:
                    equal(residual, squares + (-5*w - D - w**2)*y**2)
                elif inside:
                    equal(residual + 2*r**2*h**2,
                          (q+w*y)**2/2 + (2*X*h + y/2)**2)
                else:
                    equal(residual, squares)
    equal(sp.integrate(r**(2*k), (r, 0, a)), a**(2*k+1)/(2*k+1))
    equal(rat(2, 3) * a**2 * (2*a)**(2*k-1), 2**(2*k) * a**(2*k+1) / 3)
    print("Section 3: both signs and both velocities inside and outside, peak cost.")


def time_dependent_bound(gain):
    """Derive the coefficient from equality at R=r, then check both time signs."""
    R, c, U_T = sp.symbols("R c U_T", positive=True)
    alpha, M = sp.symbols("alpha M")
    A = (R + r) / 2
    V = alpha * A**2 - r**2/2
    surplus = 5*V + r*(V.diff(r) + V.diff(R)) - r**2
    derived_gain, = sp.solve(surplus.subs(R, r), alpha)
    equal(derived_gain, gain)
    V = V.subs(alpha, derived_gain)
    equal(r*(V.diff(R) - V.diff(r)), r**2)
    surplus = surplus.subs(alpha, derived_gain)
    equal(surplus, gain*(A-r)*(5*A+7*r))

    formula = 1 / (1/U_T - c*sp.log(T/r))
    equal(r*formula.diff(r), -c*formula**2)
    U = sp.Function("U")(r)
    D = U - M
    w = -(V + D)
    for sign in (1, -1):
        # r = |x| and R is remaining time if x>0, elapsed time if x<0.
        X = sign * r
        P = X * w * y**2
        for speed, j in ((1, 1), (-1, 4)):
            q = 2*X*h + j*y
            rate = sign*speed*P.diff(r) - sign*P.diff(R) + h*P.diff(y)
            rate = rate.subs(U.diff(r), -c*U**2/r)
            residual = square_cost(speed, X, y, h) + rate - r**2*y**2
            coeff = c*U**2 if speed == 1 else surplus + 5*D - c*U**2
            equal(sp.expand(residual - q**2 - w*y*q - coeff*y**2))

    eps, Q, W = sp.symbols("eps Q W")
    cost = 1 / (4*(1-eps))
    equal((1-eps)*Q**2 + W*y*Q + cost*U**2*y**2,
          (1-eps)*(Q + W*y/(2*(1-eps)))**2 + cost*(U**2-W**2)*y**2)
    # Derivative on a zero level set of the scaled affine approximation.
    for direction in (1, -1):
        for speed, j, slope in ((1, 1, 3), (-1, 4, 2)):
            Xs = sp.Function("Xs")(t)
            f = 2*Xs*h + j*(y + direction*h*t)
            equal(f.diff(t).subs(Xs.diff(t), direction*speed), direction*h*slope)

    # Recompute the two limits before taking the respective epsilon limits.
    m = derived_gain*T**2/4
    log_delta = sp.log(T) - (1/(m+m**2) - 1/T)/cost
    equal(sp.limit(T**2 * log_delta, T, 0, dir="+"), -rat(224, 9)*(1-eps))
    fraction, ell = sp.symbols("fraction ell", positive=True)
    log_upper = 5*log_delta.subs(eps, 1-fraction) - 2*sp.log(T)
    threshold = 4/gain
    peak = fraction*T/2
    log_lower = 7*sp.log(peak) - 5*ell/peak**2
    upper = sp.limit(T**2 * log_upper, T, 0, dir="+")
    lower = sp.limit(T**2 * log_lower, T, 0, dir="+")
    equal(upper, -rat(1120, 9)*fraction)
    equal(lower, -20*ell/fraction**2)
    lower = sp.limit(lower, ell, threshold, dir="+")
    for expression in (upper, lower):
        equal(sp.limit(expression, fraction, 1, dir="-"), -rat(1120, 9))
    equal(threshold, rat(56, 9))
    print(f"Section 4: both time directions, trace slopes, threshold {threshold}, rate -1120/9.")


def vertices():
    """Check the pulse moments and derive the least square cost on a fixed arc."""
    m, mu = sp.symbols("m mu", positive=True)
    interval = (t, mu/m - m/2, mu/m + m/2)
    equal(sp.integrate(1, interval), m)
    equal(sp.integrate(t, interval), mu)
    v = sp.symbols("v")
    q = 2*(x+t)*(h+v*t) + y+h*t+v*t**2/2
    equal(q.diff(t, 2)/2, 5*v/2)
    b0, b1 = sp.symbols("b0 b1")
    norm = sp.integrate((rat(5, 2)*t**2 + b1*t + b0)**2, (t, 0, 1))
    critical = sp.solve([norm.diff(b0), norm.diff(b1)], (b0, b1), dict=True)[0]
    equal(norm.subs(critical), rat(5, 144))
    equal(sp.integrate(t**2*(t**2/2)**2, (t, 0, T)), T**7/28)
    print("Section 5: pulse moments, least cost 5/144 on a unit arc, loss bound.")


if __name__ == "__main__":
    coefficient = loops()
    peak_bound()
    time_dependent_bound(coefficient)
    vertices()

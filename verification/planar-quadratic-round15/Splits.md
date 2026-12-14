# One vector field for all three reaction counts

The five-reaction example in [CapFive.md](CapFive.md) uses

$$
w=10^{-45},\qquad d=1+10^{-42},\qquad h=1-w^2,\qquad v=1+wd.
$$

The design starts from the two identities

$$
P=(x/2-y)^2-w^2y^2,\qquad Q-P=h(y-1)(y-v).
$$

The two nearly coincident lines where $P=0$ intersect both horizontal lines where $P=Q$. The leftmost and rightmost intersections are $p=(2(1-w),1)$ and $q=(2v(1+w),v)$. The factors of $P$ separate by order $w$, so use $u=(x/2-y)/w$, $z=(y-1)/w$ and time $\tau=wt$. In these coordinates the two Jacobian determinants are $hd$ and $vhd$. At $w=0,d=1$ the extended equations have zero trace at both points. Taking $d-1$ positive and much larger than $w$ makes the traces at $p$ and $q$ slightly negative and slightly positive, respectively. The polynomial trapping argument in [CapFive.md](CapFive.md) verifies a cycle at each point for the stated finite parameters.

## Changing the product bound

The five channels have sources $2X$, $X+Y$, $2Y$, $Y$ and $\varnothing$. Only two products contain more than three molecules. To obtain the smaller product bounds, keep the other three channels unchanged and use the following replacements cumulatively.

| New product bound | Original channel and rate | Replacement channels and rates | Combined contribution to $(P,Q)$ |
| --- | --- | --- | --- |
| Four | $2Y\to X+4Y$ at $h$ | $2Y\to X+2Y$ at $h$ and $2Y\to 3Y$ at $2h$ | $(hy^2,2hy^2)$ |
| Three | $2X\to 3X+Y$ at $1/4$ | $2X\to 3X$ and $2X\to 2X+Y$, both at $1/4$ | $(x^2/4,x^2/4)$ |

Each replacement adds one reaction and keeps the five distinct sources. The entire vector field stays fixed. Consequently the same two isolated periodic images work for the five-, six- and seven-reaction lists.

The theorems `CapFour.same_field` and `CapThree.same_field` in `LowerSplit.lean` prove equality with the original field for every real input. Both namespaces lie under `Chemical.Nests`. The lower bounds and the common attainment statement are combined in `Sharp15.lean`.

## Independent arithmetic check

Run `python3 -I check-splits.py` from the package directory. The checker needs Python 3.9 or newer and uses only the standard library. It reads all three reaction lists, reconstructs the coefficients, checks the equilibrium and chart identities, differentiates the two displayed barrier polynomials and checks the error and sign bounds with rational arithmetic. Six values suffice for each quadratic chart identity because a quadratic vanishing at the origin, both unit vectors, their negatives and $(1,1)$ has all six coefficients zero.

The checker imports no generator code. Lean verifies the dynamical conclusion, including isolation and disjoint interiors.

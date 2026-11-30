# Contact density of hyperbolic penny graphs

Fix a diameter $d$ and pack equal circles in the hyperbolic plane of curvature $-1$. Count each pair of touching circles once. The largest possible number of such pairs divided by the number of circles tends to a limit $c(d)$.

For every $d\ge 0.547858$ other than the edge length of the order-seven triangular tiling, we obtain
$$
c(d)<\frac{7-\sqrt5}{2}=2.381966011\ldots.
$$
The order-seven tiling attains the right side. Sagmeister and Swanepoel proved the strict comparison above $0.661138087\ldots$ with one possible exception. At that exceptional diameter, where five triangles and a square fit around a vertex, we obtain $c(d)<2.377384$. The comparison for diameters below $0.547858$ and the separate conjecture about the maximum number of contacts for each finite number of circles remain open. [Sagmeister and Swanepoel, *Penny graphs in the hyperbolic plane*](https://arxiv.org/html/2512.24832v1).

The new estimate counts the area lost at a boundary vertex when the angles of the incident triangles cannot fit the tangent directions that would maximize the area along both edges. The face count also uses the extra area of certain rhombi. Distinguishing the two ways two marked rhombi can meet gives the last improvement in the cutoff.

- [Boundary-angle proof](penny_density.md) derives the boundary inequality, handles the exceptional diameter, and proves the comparison down to $0.6124821$.
- [Adjacent rhombi](two_rhombus_extension.md) extends the comparison to $0.547858$.
- [Numerical certificate](certify_penny_bounds.py) verifies the trigonometric and numerical comparisons using outward-rounded real balls. With Python and `python-flint==0.8.0` installed, run `python certify_penny_bounds.py`. It checks 199 closed intervals for the first rhombus estimate and 126 for the second.
- [Contact bounds in Lean](ContactBounds.lean) proves the disk edge inequality, its sum over a boundary, and the face-count implications used in the density bounds.
- [Boundary angles in Lean](BoundaryAngles.lean) verifies the line integral along a geodesic in the upper half-plane, the direction of the terminal tangent and the summed area loss at boundary vertices. Both Lean files import Mathlib. The identification of the extremal graph, the face classifications and their geometric inputs are justified in the written proofs.


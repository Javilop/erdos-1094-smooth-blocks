# Vertical pairs in Section 8

Run `python3 -B verify.py` here with Lean 4.36.0 and `leanchecker` on PATH. The script compiles both files in a clean temporary directory, inspects six axiom reports, alters each target type separately in a negative test and replays the originals in a fresh kernel. It allows only `propext`, `Classical.choice` and `Quot.sound`. The two files import Lean's `Init` and the local module.

## What the proof checks

Normalise the first two times to 0 and 1. Multiply intercepts and slopes by a common denominator to put them in the integers. For the intersection count, also clear the denominators of the remaining times by scaling the sets of images and the times together. These dilations preserve equalities and cardinalities.

- `pair_bound` proves a counting form of Cauchy–Schwarz by constructing the lists of ordered pairs in each fibre. It applies both to pairs of functions sharing an intercept and to pairs of triples with common image under $F$.
- `recover` and `inject` show that the code $(y_1-z_1,x_1,x_2+y_2)$ determines an ordered collision. They require that the second slope of a retained triple determine its intercept. This follows from distinct slopes in the paper.
- `collision` proves $|W|^2\le |C||B|\,|H||A||B|$ from the lists of shifts $H$, values at time zero $A$, values at time one $B$ and doubled midpoint values $C$. Here $H$ and $C$ denote lists local to this count.
- `charge` injects the requests $(h,v)$ at a nonzero time $q$ into pairs $(v,v-qh)$ of values. `budget` sums these bounds. To bound the sum of maximal intersections, assign each shift to one time attaining its maximum and list the corresponding requests there.

The choice of a maximizing time, midpoint interpolation, the recursive application to each shift, removal of constants, entropy estimate and number-theoretic application are arguments in the paper. These files only formalize the stated finite steps. The negative tests check rejection of a changed type by the given proof term. They do not prove the negation of the changed statement.

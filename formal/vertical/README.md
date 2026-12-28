# Vertical pairs in Section 8

Run `python3 -B verify.py` here with Lean 4.36.0 and `leanchecker` on PATH. The script compiles the three modules in a clean temporary directory, inspects ten dependency reports, alters each target type separately in a negative test and replays the originals in a fresh kernel. It allows only `propext`, `Classical.choice` and `Quot.sound`. The modules import only Lean's `Init` and local files.

## What the proof checks

Normalise the first two times to 0 and 1. Multiply intercepts and slopes by a common denominator to put them in the integers. For the intersection count, also clear the denominators of the remaining times by scaling the sets of images and the times together. These dilations preserve equalities and cardinalities.

- `pair_bound` proves a counting form of Cauchy–Schwarz by constructing the lists of ordered pairs in each fibre. It applies both to pairs of functions sharing an intercept and to pairs of triples with common image under $F$.
- `recover` and `inject` show that the code $(y_1-z_1,x_1,x_2+y_2)$ determines an ordered collision. They require that the second slope of a retained triple determine its intercept. This follows from distinct slopes in the paper.
- `collision` proves $|W|^2\le |C||B|\,|H||A||B|$ from the lists of shifts $H$, values at time zero $A$, values at time one $B$ and doubled midpoint values $C$. Here $H$ and $C$ denote lists local to this count.
- `charge` injects the requests $(h,v)$ at a nonzero time $q$ into pairs $(v,v-qh)$ of values. `budget` sums these bounds. To bound the sum of maximal intersections, assign each shift to one time attaining its maximum and list the corresponding requests there.

[Times.lean](Times.lean) adds four audited statements for the last application. In [the supplement](../../TIMES-bdrwh3.md), take the Lean parameters H and L to be the time bound J and the retained size threshold respectively.

- `findSix` applies two fiber counts and avoids repetitions.
- `patternLength` counts the ordered list, including its two final times.
- `selectTimes` repeats the choice on fresh elements.
- `commonTimes` finds a common list on a subfamily with the stated power loss. The definition of `Pattern` supplies both equations. The separate `Nodup` condition makes every time distinct.

The choice of a maximizing time, midpoint interpolation, the recursive application to each shift, removal of constants, entropy estimate and number-theoretic application are arguments in the paper. These files only formalize the stated finite steps. The negative tests check rejection of a changed type by the given proof term. They do not prove the negation of the changed statement.

import PlanarCycles.TheoremB
import PlanarCycles.Examples
import PlanarCycles.CompositeParameter
import PlanarCycles.CompositeProgression
import PlanarCycles.CompositeExactProgression
import PlanarCycles.CompositeSeparation
import PlanarCycles.ConicWalk
import PlanarCycles.PrimeThreshold
import PlanarCycles.CompositeExample
import PlanarCycles.CompositeBound
import PlanarCycles.CompositeFamily
import PlanarCycles.SharpBound
import PlanarCycles.ThresholdMinimum
import PlanarCycles.TransferConic
import PlanarCycles.CompositeExactUpper
import PlanarCycles.EligibleWalk
import PlanarCycles.RationalExistence
import PlanarCycles.TheoremA
import PlanarCycles.TheoremC
import PlanarCycles.PrimeExamples
import PlanarCycles.PrimeFormula
import PlanarCycles.CompositeExact
import PlanarCycles.CompositeExamples
import PlanarCycles.CompositeGap

/-!
# Odd coplanar vector cycles in three dimensions

- `PlanarCycles.theorem_A` gives the lattice criterion and the bounds on both minima.
- `PlanarCycles.theorem_B` prescribes prime minima and squarefree parts.
- `PlanarCycles.theorem_C_formula` gives the rational minimum at twice an odd prime.
- `PlanarCycles.minimum_iff_scan` certifies the finite test for prime inputs.

For squarefree composite inputs the same expression can stay at seven
while the true rational minimum grows without bound. See
`PlanarCycles.composite_unbounded_gap_infinite` and
`PlanarCycles.composite_exact_minimum`. The latter prescribes the minimum
for any prime in either of two residue classes modulo forty.
-/

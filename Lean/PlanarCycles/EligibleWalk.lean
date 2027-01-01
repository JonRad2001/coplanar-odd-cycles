import PlanarCycles.ConicWalk
import PlanarCycles.TransferConic

/-!
# Realizing eligible products at twice an odd prime
-/

namespace PlanarCycles

/-- An eligible squarefree product `d*r ≡ 3 (mod 8)` with `0 < d < r`
gives a rational planar walk of length `r` and squared step length `2*p`. -/
theorem eligible_walk {p r d : ℕ} (hp : p.Prime) (ho : Odd p) (hr : r.Prime)
    (hd : 0 < d) (hlt : d < r) (hD : (d*r) % 8 = 3) (hs : Squarefree (d*r))
    (he : ∀ q : ℕ, q.Prime → q ∣ d*r → NegSquare q (2*p)) :
    ∃ L : List QVec, QWalk (2*p) L ∧ L.length = r :=
  walk_of_transfer_conic ho hr hd hlt hD fun _ hh hh8 hc hdiv =>
    transfer_conic hp ho hD hs he hh hh8 hc hdiv

end PlanarCycles

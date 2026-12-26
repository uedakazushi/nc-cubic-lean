/- The coordinate directions of the multiplicative torus. -/
module
public import NcCubic.PaperToricDual
public import NcCubic.PaperToricLaurent

@[expose] public noncomputable section
namespace NcCubic.Paper.Toric
open Infinitesimal TrivSqZeroExt
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def infinitesimalUnit (a : R) : (DualNumber R)ˣ where
  val := pair 1 a
  inv := pair 1 (-a)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

def flow (R : Type) [CommRing R] (i : Fin n) : Tuple n (DualNumber R) :=
  fun j => infinitesimalUnit (if i = j then 1 else 0)

theorem reduce_flow (i : Fin n) : transport (reduce R) (flow R i) = 1 := by
  funext j
  apply Units.ext
  rfl

theorem transport_flow (i : Fin n) (e : R →ₐ[ℂ] S) :
    transport (dualMap e) (flow R i) = flow S i := by
  funext j
  apply Units.ext
  change pair (e 1) (e (if i = j then 1 else 0)) = pair 1 (if i = j then 1 else 0)
  split <;> simp

theorem flow_mul (i j : Fin n) (a : R) : ((flow R i j : DualNumber R) * (extend R a)).snd =
    if i = j then a else 0 := by
  rw [DualNumber.snd_mul]
  change 1 * 0 + (if i = j then 1 else 0) * a = _
  split <;> simp

end NcCubic.Paper.Toric

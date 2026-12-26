/- The coordinate directions of the multiplicative torus and the two
independent parameters used to commute their infinitesimal actions. -/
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

theorem transport_mul (e : R →ₐ[ℂ] S) (t s : Tuple n R) :
    transport e (t*s) = transport e t * transport e s := by
  ext i
  exact map_mul e (t i : R) (s i : R)

theorem swap_flow (i : Fin n) :
    transport (swap R) (flow (DualNumber R) i) =
      transport (S := DualNumber (DualNumber R)) (extend (DualNumber R)) (flow R i) := by
  funext j
  apply Units.ext
  change (swap R) (pair 1 (if i = j then 1 else 0)) =
    extend (DualNumber R) (pair 1 (if i = j then 1 else 0))
  split <;> rfl

def second (R : Type) [CommRing R] [Algebra ℂ R] (i j : Fin n) :
    Tuple n (DualNumber (DualNumber R)) :=
  flow (DualNumber R) j * transport (S := DualNumber (DualNumber R)) (extend (DualNumber R)) (flow R i)

theorem swap_second (i j : Fin n) : transport (swap R) (second R i j) = second R j i := by
  rw [second,transport_mul,swap_flow,transport_comp,swap_extend,transport_flow,second]
  funext k
  apply Units.ext
  exact mul_comm ((transport (S := DualNumber (DualNumber R)) (extend (DualNumber R))
    (flow R j) k : DualNumber (DualNumber R))) (flow (DualNumber R) i k : DualNumber (DualNumber R))

theorem swap_composite :
    (swap R).comp ((extend (DualNumber R)).comp (extend R)) =
      (extend (DualNumber R)).comp (extend R) := by
  apply AlgHom.ext
  intro x
  rfl

theorem flow_mul (i j : Fin n) (a : R) : ((flow R i j : DualNumber R) * (extend R a)).snd =
    if i = j then a else 0 := by
  rw [DualNumber.snd_mul]
  change 1 * 0 + (if i = j then 1 else 0) * a = _
  split <;> simp

end NcCubic.Paper.Toric

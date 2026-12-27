/- An invertible change of coordinates and its equation scalar on the
local ring of any point spread to a common principal neighbourhood,
with the same equality of cubics. The base need not be reduced,
Noetherian or local. -/
module
public import NcCubic.PolarSpreadLocalization
public import NcCubic.PaperFamilyChange

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family MvPolynomial
variable {A : Type*} [CommRing A] {N : ℕ}
    (F G : Equation N A) (p : Ideal A) [p.IsPrime]

namespace Spread

/-- Lift the entries first and shrink until the determinant and the
equation scalar are simultaneously invertible. -/
theorem lift_change (g : Change N (Stalk p)) :
    ∃ (t : p.primeCompl) (k : Change N (Neighbourhood p t)), Change.base (germ p t) k = g := by
  let x : Option (Fin N × Fin N) → Stalk p :=
    fun i => i.elim g.2.val (fun ij => g.1.val ij.1 ij.2)
  obtain ⟨t,y,hy⟩ := lift_entries p x
  let M := Matrix.of (fun i j => y (some (i,j)))
  let a := y none
  have he : M.map (germ p t) = g.1.val := Matrix.ext fun i j => hy (some (i,j))
  have ha : germ p t a = g.2.val := hy none
  have hu : IsUnit (germ p t (M.det * a)) := by
    rw [map_mul,RingHom.map_det,RingHom.mapMatrix_apply,he,ha]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit).mul g.2.isUnit
  obtain ⟨u,hu⟩ := shrink_unit p t _ hu
  rw [map_mul,RingHom.map_det,RingHom.mapMatrix_apply] at hu
  have hm := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hu)
  have hv := isUnit_of_mul_isUnit_right hu
  refine ⟨t*u,(hm.unit,hv.unit),Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · apply Matrix.ext
    intro i j
    exact (germ_next_apply p t u (M i j)).trans (hy (some (i,j)))
  · exact (germ_next_apply p t u a).trans ha

def error (t : p.primeCompl) (k : Change N (Neighbourhood p t)) :=
  Change.cubic k (F.base (algebraMap A _)).form - (G.base (algebraMap A _)).form

theorem error_germ (t : p.primeCompl) (k : Change N (Neighbourhood p t)) :
    map (germ p t) (error F G p t k) =
      Change.cubic (Change.base (germ p t) k) (F.base (algebraMap A _)).form -
        (G.base (algebraMap A _)).form := by
  simp only [error,Equation.base,map_sub,← Change.cubic_base,map_map,germ_comp]

theorem error_next (t u : p.primeCompl) (k : Change N (Neighbourhood p t)) :
    map (nextMap p t u) (error F G p t k) =
      error F G p (t*u) (Change.base (nextMap p t u) k) := by
  simp only [error,Equation.base,map_sub,← Change.cubic_base,map_map,next_comp]

end Spread

open Spread

/-- Spread a specified representative in GL × Gₘ. Both the matrix
and the scalar specialise to the given ones at p. -/
theorem spread (g : Change N (Localization.AtPrime p))
    (hg : Change.cubic g (F.base (algebraMap A _)).form = (G.base (algebraMap A _)).form) :
    ∃ (t : A) (_ : t ∉ p) (f : Localization.Away t →+* Localization.AtPrime p)
      (k : Change N (Localization.Away t)),
      f.comp (algebraMap A _) = algebraMap A _ ∧
      Change.cubic k (F.base (algebraMap A _)).form = (G.base (algebraMap A _)).form ∧
      Change.base f k = g := by
  obtain ⟨t,k,hk⟩ := Spread.lift_change p g
  have hz : map (germ p t) (error F G p t k) = 0 := by rw [error_germ,hk,hg,sub_self]
  obtain ⟨u,hu⟩ := shrink_zero p t _ hz
  rw [error_next] at hu
  refine ⟨↑(t*u),(t*u).property,germ p (t*u),Change.base (nextMap p t u) k,
    germ_comp _ _,sub_eq_zero.mp hu,?_⟩
  rw [Change.base_comp,germ_next,hk]

end NcCubic.Paper.Moving

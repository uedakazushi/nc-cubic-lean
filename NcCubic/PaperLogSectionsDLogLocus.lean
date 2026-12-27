/- The precise domain for logarithms on an affine chart is the
basic open of the product. Restricting makes every factor a unit. -/
module
public import NcCubic.PaperLogSectionsDLogChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) {p : ℕ} {U : X.Opens}

open LowTwist.Variety (res)
namespace Locus
variable (q : Fin (p+1) → Γ(X,U))

abbrev domain := X.basicOpen (∏ i, q i)
abbrev below : domain q ≤ U := X.basicOpen_le _
abbrev coordinate (i : Fin (p+1)) : Γ(X,domain q) := res (below q) (q i)

theorem domain_mem (P : X) :
    P ∈ domain q ↔ P ∈ U ∧ ∀ i, P ∈ X.basicOpen (q i) := by
  by_cases h : P ∈ U
  · rw [domain,X.mem_basicOpen _ P h,map_prod,IsUnit.prod_univ_iff,and_iff_right h]
    exact forall_congr' fun i => (X.mem_basicOpen (q i) P h).symm
  · exact iff_of_false (fun hP => h (below q hP)) (fun hP => h hP.1)

theorem isUnit (i : Fin (p+1)) : IsUnit (coordinate q i) := by
  apply isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (coordinate q) (Finset.mem_univ i))
  unfold coordinate
  rw [← map_prod]
  exact X.toRingedSpace.isUnit_res_basicOpen (∏ i, q i)

def inverse (i : Fin (p+1)) : Γ(X,domain q) := ↑((isUnit q i).unit⁻¹)

theorem mul_inverse (i : Fin (p+1)) : coordinate q i * inverse q i = 1 :=
  (isUnit q i).unit.val_inv

theorem local_log (hU : IsAffineOpen U) (d w : Fin (p+1) → ℕ) (c : ℕ)
    (hd : ∀ j, d j = c * w j) (hw : w 0 = 1) :
    restrict (differentialForms f p) (below q) (localForm f d q) =
      ((c : Γ(X,domain q)) * ∏ i, coordinate q i) •
        logWedge f (ratio w (coordinate q) (inverse q)) (ratioInv w (coordinate q) (inverse q)) := by
  rw [localForm_restrict]
  exact localForm_log f (hU.basicOpen _) d w c hd hw _ _ (mul_inverse q)

end Locus
end NcCubic.Paper.Log.Sections

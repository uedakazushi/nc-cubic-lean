/- Restricting a relative biderivation to an étale chart.
The absolute derivation in each argument extends uniquely by the
base-change theorem for Kähler differentials. -/
module
public import NcCubic.PaperAutTest
public import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Restriction
open MvPolynomial Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

section
variable {T L : Type} [CommRing T] [CommRing L] [Algebra T L] [Algebra.FormallyEtale T L]

theorem extend (d : T → L) (ha : ∀ x y, d (x+y) = d x + d y)
    (hm : ∀ x y, d (x*y) = algebraMap T L x * d y + algebraMap T L y * d x) :
    ∃ D : L → L, (∀ x y, D (x+y) = D x + D y) ∧
      (∀ x y, D (x*y) = x * D y + y * D x) ∧ ∀ x, D (algebraMap T L x) = d x := by
  let f : T →+ L := ⟨⟨d,by simpa only [zero_add,add_eq_left] using (ha 0 0).symm⟩,ha⟩
  let δ : Derivation ℤ T L := .mk' f.toIntLinearMap (fun x y => by
    rw [Algebra.smul_def,Algebra.smul_def]
    exact hm x y)
  let u := (δ.liftKaehlerDifferential.liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ T L).symm.toLinearMap
  let D := KaehlerDifferential.D ℤ L
  refine ⟨fun x => u (D x),fun x y => ?_,fun x y => ?_,fun x => ?_⟩
  · dsimp only; rw [map_add,map_add]
  · dsimp only; rw [D.leibniz,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  · dsimp only [u,D,LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_one_tmul,δ.liftKaehlerDifferential_comp_D]
    rfl

theorem vanish (T : Type) [CommRing T] [Algebra T L] [Algebra.FormallyEtale T L]
    (d : L → L) (ha : ∀ x y, d (x+y) = d x + d y)
    (hm : ∀ x y, d (x*y) = x * d y + y * d x)
    (hz : ∀ x : T, d (algebraMap T L x) = 0) (z : L) : d z = 0 := by
  let l : L →ₗ[T] L := {
    toFun := d
    map_add' := ha
    map_smul' := by
      intro a x
      change d (a • x) = a • d x
      rw [Algebra.smul_def,Algebra.smul_def,hm,hz,mul_zero,add_zero] }
  let δ : Derivation T L L := .mk' l hm
  change δ z = 0
  rw [← δ.liftKaehlerDifferential_comp_D,
    Subsingleton.elim (KaehlerDifferential.D T L z) 0,map_zero]

end

end NcCubic.Paper.SchemeAut.Restriction

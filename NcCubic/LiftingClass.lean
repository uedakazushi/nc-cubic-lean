/- The component values of a correction, up to a common scalar. -/
module
public import NcCubic.LiftingSolvable

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry
attribute [local instance] secAlg
set_option maxHeartbeats 600000
variable {n d : ℕ} {I : (P n).IdealSheafData} {F : A0 n d} {q : ℕ}
    [Smooth (projection I)] (hd : Positive I) (hq : 1 ≤ q)

def offset : Sec (I^q) →ₗ[ℂ] Classes I :=
  (classOf I).comp (valuesEquiv I q hq hd).toLinearMap

theorem offset_zero (t : Sec (I^q)) :
    offset hd hq t = 0 ↔ ∃ c : ℂ, t = scalar (projection (I^q)) c := by
  change classOf I (valuesEquiv I q hq hd t) = 0 ↔ _
  rw [class_zero]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,(valuesEquiv I q hq hd).injective (hc.trans (equiv_scalar _ _ _ _ _).symm)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,equiv_scalar _ _ _ _ _⟩

theorem offset_eq {h g : A0 n d} {t u : Sec (I^q)}
    (hs : Solution I F q h t) (hs' : Solution I F q g u)
    (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    (he : restriction F h = restriction F g) : offset hd hq t = offset hd hq u := by
  obtain ⟨c,_,hc⟩ := hs.compare hs' hn hi he
  rw [hc,map_add,(offset_zero hd hq _).mpr ⟨c,rfl⟩,add_zero]

variable (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    [Nonempty I.subscheme]

omit [Smooth (projection I)] in
include hd hn hi in
theorem solution_of_section (s : onSections I F (q+1)) :
    ∃ h : A0 n d, ∃ t : Sec (I^q), restriction F h = s.val ∧ Solution I F q h t := by
  obtain ⟨h,he⟩ := restriction_surj F hn (dim_pos I hd) s.val
  obtain ⟨t,ht⟩ := Solution.exists_of_along hn hi (q := q) (h := h) (he.symm ▸ s.property)
  exact ⟨h,t,he,ht⟩

def liftClass (s : onSections I F (q+1)) : Classes I :=
  offset hd hq (solution_of_section hd hn hi s).choose_spec.choose

theorem liftClass_eq (s : onSections I F (q+1)) {h : A0 n d} {t : Sec (I^q)}
    (he : restriction F h = s.val) (hs : Solution I F q h t) :
    liftClass hd hq hn hi s = offset hd hq t := by
  obtain ⟨he',hs'⟩ := (solution_of_section hd hn hi s).choose_spec.choose_spec
  exact offset_eq hd hq hs' hs hn hi (he'.trans he.symm)

def delta : onSections I F (q+1) →ₗ[ℂ] Classes I where
  toFun := liftClass hd hq hn hi
  map_add' s z := by
    obtain ⟨h,t,e,ht⟩ := solution_of_section hd hn hi s
    obtain ⟨g,u,e',hu⟩ := solution_of_section hd hn hi z
    rw [liftClass_eq hd hq hn hi s e ht,liftClass_eq hd hq hn hi z e' hu,← map_add]
    exact liftClass_eq hd hq hn hi _ (by rw [map_add,e,e']; rfl) (ht.add hu)
  map_smul' b s := by
    obtain ⟨h,t,e,ht⟩ := solution_of_section hd hn hi s
    rw [liftClass_eq hd hq hn hi s e ht,RingHom.id_apply,← map_smul]
    exact liftClass_eq hd hq hn hi _ (by rw [map_smul,e]; rfl) (ht.smul b)

end NcCubic.Paper.Lifting

/- A cyclic relative triderivation is detected on generators of an
affine cover. Localization and sheaf separatedness are used to pass
from those generators to arbitrary functions on every open. -/
module

public import NcCubic.PaperJacobiSheaf

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open AlgebraicGeometry CategoryTheory Geometry Geometry.AffineSmoothness

variable {Z : Scheme} (f : Z ⟶ Spec (CommRingCat.of ℂ))

abbrev Raw (Z : Scheme) := ∀ U : Z.Opens, Γ(Z,U) → Γ(Z,U) → Γ(Z,U) → Γ(Z,U)

/-- The coefficient action is the actual structure morphism on each open. -/
def Operations : ModuleCat ℂ := by
  letI (U : Z.Opens) : Algebra ℂ Γ(Z,U) := (coefficientMap f U).toAlgebra
  exact ModuleCat.of ℂ (Raw Z)

def evaluate (B : Operations f) : Raw Z := B

theorem evaluate_smul (t : ℂ) (B : Operations f) (U : Z.Opens) (a b c : Γ(Z,U)) :
    evaluate f (t • B) U a b c = coefficientMap f U t * evaluate f B U a b c := rfl

structure Laws (T : Raw Z) : Prop where
  restrict : ∀ {U V : Z.Opens} (h : V ≤ U) (a b c : Γ(Z,U)),
    Z.presheaf.map (homOfLE h).op (T U a b c) =
      T V (Z.presheaf.map (homOfLE h).op a) (Z.presheaf.map (homOfLE h).op b)
        (Z.presheaf.map (homOfLE h).op c)
  cyclic : ∀ U a b c, T U a b c = T U b c a
  constant : ∀ U t a b, T U (coefficientMap f U t) a b = 0
  add : ∀ U a b c d, T U (a+b) c d = T U a c d + T U b c d
  leibniz : ∀ U a b c d, T U (a*b) c d = a * T U b c d + b * T U a c d

theorem coeff_restrict {U V : Z.Opens} (h : V ≤ U) (t : ℂ) :
    Z.presheaf.map (homOfLE h).op (coefficientMap f U t) = coefficientMap f V t := by
  unfold coefficientMap
  simp only [RingHom.comp_apply]
  exact congrArg (fun g => g ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv t))
    (f.appLE_map (U := ⊤) (V := U) (V' := V) le_top (homOfLE h).op)

def triderivations : Submodule ℂ (Operations f) where
  carrier := {B | Laws f (evaluate f B)}
  zero_mem' := by
    change Laws f 0
    constructor <;> intros <;> simp
  add_mem' := by
    intro B D hB hD
    change Laws f (evaluate f B) at hB
    change Laws f (evaluate f D) at hD
    change Laws f (evaluate f B + evaluate f D)
    constructor
    · intro U V h a b c
      simp only [Pi.add_apply, map_add, hB.restrict, hD.restrict]
    · intro U a b c
      exact congrArg₂ (· + ·) (hB.cyclic U a b c) (hD.cyclic U a b c)
    · intro U t a b
      simp only [Pi.add_apply, hB.constant, hD.constant, add_zero]
    · intro U a b c d
      simp only [Pi.add_apply, hB.add, hD.add]
      ring
    · intro U a b c d
      simp only [Pi.add_apply, hB.leibniz, hD.leibniz]
      ring
  smul_mem' := by
    intro t B hB
    change Laws f (evaluate f B) at hB
    change Laws f (evaluate f (t • B))
    constructor
    · intro U V h a b c
      simp only [evaluate_smul, map_mul, coeff_restrict, hB.restrict]
    · intro U a b c
      simp only [evaluate_smul, hB.cyclic U a b c]
    · intro U r a b
      simp only [evaluate_smul, hB.constant, mul_zero]
    · intro U a b c d
      simp only [evaluate_smul, hB.add, mul_add]
    · intro U a b c d
      simp only [evaluate_smul, hB.leibniz]
      ring

def sheafSchouten (B D : StructureSheafBiderivation Z)
    (hB : B.IsRelative f) (hD : D.IsRelative f) : triderivations f :=
  ⟨Schouten.onOpens B D,
    ⟨Schouten.restrict B D, Schouten.cyclic B D, Schouten.constant_left B D f hB hD,
      Schouten.add_left B D, Schouten.leibniz_left B D⟩⟩

section Ext
variable {f} {T : Raw Z} (hT : Laws f T)
include hT

theorem extend_three {U : Z.Opens} {ι : Type*} (v : ι → Γ(Z,U))
    (he : ∀ b c, (∀ i, T U (v i) b c = 0) → ∀ a, T U a b c = 0)
    (h : ∀ i j k, T U (v i) (v j) (v k) = 0) : ∀ a b c, T U a b c = 0 := by
  intro a b c
  apply he
  intro i
  rw [hT.cyclic]
  apply he
  intro j
  rw [hT.cyclic]
  apply he
  exact fun k => h k i j

theorem basic_zero {U : Z.Opens} (hU : IsAffineOpen U)
    (h : ∀ a b c, T U a b c = 0) (r : Γ(Z,U)) :
    ∀ a b c, T (Z.basicOpen r) a b c = 0 := by
  have := hU.isLocalization_basicOpen r
  let g := algebraMap Γ(Z,U) Γ(Z,Z.basicOpen r)
  apply extend_three hT g
  · intro b c he a
    obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (.powers r) a
    have hu : IsUnit (g s) := IsLocalization.map_units Γ(Z,Z.basicOpen r) s
    apply hu.mul_left_cancel
    have hp := he p
    change a * g s = g p at hs
    rw [← hs, hT.leibniz, he, mul_zero, zero_add] at hp
    exact hp.trans (mul_zero _).symm
  · intro a b c
    have ht := hT.restrict (Z.basicOpen_le r) a b c
    rw [h, map_zero] at ht
    exact ht.symm

theorem cover_zero {ι : Type} (W : ι → Z.Opens) (hW : ∀ i, IsAffineOpen (W i))
    (hcov : ⨆ i, W i = ⊤) (h : ∀ i a b c, T (W i) a b c = 0) : T = 0 := by
  funext U a b c
  apply TopCat.Presheaf.section_ext Z.sheaf
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x ∈ W i := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [hcov]; exact TopologicalSpace.Opens.mem_top x)
  obtain ⟨r,hr,hxr⟩ := (hW i).exists_basicOpen_le ⟨x,hx⟩ hi
  have hres : Z.presheaf.map (homOfLE hr).op (T U a b c) =
      Z.presheaf.map (homOfLE hr).op 0 := by
    rw [hT.restrict, basic_zero hT (hW i) (h i) r, map_zero]
  exact (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hr) x hxr (T U a b c)).symm.trans
    ((congrArg (Z.presheaf.germ _ x hxr) hres).trans
      (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hr) x hxr 0))

end Ext
end NcCubic.Paper.JacobiRestriction

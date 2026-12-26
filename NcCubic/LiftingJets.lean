/- Vanishing along the centre in the ambient space and on the
hypersurface. Sections on the latter are sections of the actual pullback. -/
module
public import NcCubic.LiftingRestriction
public import NcCubic.Geometry.TwistSumSections

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Geometry.ProjectiveCoordinateDerivatives
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000

variable {n d : ℕ} (I : (P n).IdealSheafData)

abbrev H0 (M : (P n).Modules) := Γ(M,⊤)

scoped instance (M : (P n).Modules) : Module ℂ (H0 M) :=
  Module.compHom (H0 M) (scalar (base n))

abbrev Homogeneous (n d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ d

def polynomial : Homogeneous n d ≃ₗ[ℂ] H0 (line n d) :=
  Geometry.degreeSectionEquiv ℂ n d

abbrev A0 (n d : ℕ) := H0 (line n d)
variable (F : A0 n d)
abbrev B0 := H0 (onDivisor (line n d) F)
abbrev unitMap := restrictTo (line n d) F

def restriction : A0 n d →ₗ[ℂ] B0 F :=
  ((ModuleCat.restrictScalars (scalar (base n))).map ((glob (P n)).map (unitMap F))).hom

theorem restriction_surj (hn : F ≠ 0) (hn' : 0 < n) :
    Function.Surjective (restriction F) :=
  global_surj (line n d) F hn (first_zero hn')

theorem restriction_zero (hn : F ≠ 0) (s : A0 n d) :
    restriction F s = 0 ↔ ∃ c : ℂ, c • F = s := by
  have h : restriction F s = 0 ↔ ∃ c : Γ(P n,⊤), c • (F : Γ(line n d,⊤)) = s := by
    have h := local_zero (line n d) F hn ⊤ s
    rw [show (homOfLE (le_top : (⊤ : (P n).Opens) ≤ ⊤)).op = 𝟙 _ from rfl,
      (line n d).presheaf.map_id] at h
    exact h
  rw [h]
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨b,rfl⟩ := (ambient_constants n).surjective c
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨scalar (base n) b,rfl⟩

variable (r : ℕ)

def Vanishes (s : A0 n d) : Prop :=
  ∀ j : Fin (n+1), loc d j s ∈ (I.ideal (aff j))^r

def Along (t : B0 F) : Prop :=
  ∀ j : Fin (n+1), ∃ a ∈ (I.ideal (aff j))^r,
    (unitMap F).app (coordinateOpen j) (a • generator d j le_rfl) =
      (onDivisor (line n d) F).presheaf.map (homOfLE le_top).op t

theorem loc_csmul (j : Fin (n+1)) (b : ℂ) (s : A0 n d) :
    loc d j (b • s) = atOpen (coordinateOpen j) (scalar (base n) b) * loc d j s :=
  loc_smul d j (scalar (base n) b) s

def ambientSections (d : ℕ) : Submodule ℂ (A0 n d) where
  carrier := {s | Vanishes I r s}
  add_mem' := by
    intro x y hx hy j
    rw [loc_add]
    exact Ideal.add_mem _ (hx j) (hy j)
  smul_mem' := by
    intro b s hs j
    rw [loc_csmul]
    exact Ideal.mul_mem_left _ _ (hs j)
  zero_mem' := by
    intro j
    convert (I.ideal (aff j)^r).zero_mem using 1
    unfold loc
    rw [map_zero,map_zero]

def onSections : Submodule ℂ (B0 F) where
  carrier := {t | Along I F r t}
  add_mem' := by
    intro x y hx hy j
    obtain ⟨a,ha,ea⟩ := hx j
    obtain ⟨b,hb,eb⟩ := hy j
    exact ⟨a+b,Ideal.add_mem _ ha hb,by rw [add_smul,map_add,ea,eb,map_add]⟩
  smul_mem' := by
    intro b t ht j
    obtain ⟨a,ha,ea⟩ := ht j
    let c := scalar (base n) b
    refine ⟨atOpen (coordinateOpen j) c * a,Ideal.mul_mem_left _ _ ha,?_⟩
    change _ = (onDivisor (line n d) F).presheaf.map (homOfLE le_top).op
      (c • (t : Γ(onDivisor (line n d) F,⊤)))
    rw [mul_smul,Scheme.Modules.Hom.app_smul,ea,Scheme.Modules.map_smul]
    rfl
  zero_mem' := by
    intro j
    exact ⟨0,Ideal.zero_mem _,by rw [zero_smul,map_zero,map_zero]⟩

end NcCubic.Paper.Lifting

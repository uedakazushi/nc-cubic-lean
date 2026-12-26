/- The sign and the quotient by the constants in the obstruction space. -/
module
public import NcCubic.LiftingFirst

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard secAlg
set_option maxHeartbeats 650000

variable {n : ℕ} (I : (P n).IdealSheafData)

abbrev idealH1 : ModuleCat ℂ :=
  (ModuleCat.restrictScalars (scalar (base n))).obj (first (idealModule I))

def connecting : Sec I →ₗ[ℂ] idealH1 I where
  toFun x := boundary (closed_exact I) x
  map_add' x y := (boundary (closed_exact I)).hom.map_add x y
  map_smul' b x := (boundary (closed_exact I)).hom.map_smul (scalar (base n) b) x

theorem connecting_zero (x : Sec I) :
    connecting I x = 0 ↔ ∃ c : ℂ, scalar (projection I) c = x := by
  have h : connecting I x = 0 ↔ ∃ s : Γ(P n,⊤), I.subschemeι.appTop s = x :=
    boundary_exact (closed_exact I) x
  rw [h]
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨c,rfl⟩ := (ambient_constants n).surjective s
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨scalar (base n) c,rfl⟩

theorem connecting_surj (hn : 0 < n) : Function.Surjective (connecting I) :=
  boundary_surj (closed_exact I) (first_zero hn)

def diagonal : Submodule ℂ (Constants I) where
  carrier := {v | ∃ c : ℂ, v = fun _ => c}
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,rfl⟩
  smul_mem' := by
    rintro b _ ⟨a,rfl⟩
    exact ⟨b*a,rfl⟩
  zero_mem' := ⟨0,rfl⟩

abbrev Classes := Constants I ⧸ diagonal I

def classOf := (diagonal I).mkQ

theorem class_zero (v : Constants I) :
    classOf I v = 0 ↔ ∃ c : ℂ, v = fun _ => c :=
  Submodule.Quotient.mk_eq_zero _

theorem zero_class_of_connected [ConnectedSpace I.subscheme] (v : Constants I) :
    classOf I v = 0 := by
  obtain ⟨x⟩ := ‹ConnectedSpace I.subscheme›.toNonempty
  rw [class_zero]
  exact ⟨v (.mk x),funext (fun y => congrArg v (Subsingleton.elim y _))⟩

variable [Smooth (projection I)] [Nonempty I.subscheme] (hd : Positive I)
    (q : ℕ) (hq : 1 ≤ q)

def minusBoundary : Constants I →ₗ[ℂ] idealH1 (I^q) :=
  -((connecting (I^q)).comp (valuesEquiv I q hq hd).symm.toLinearMap)

omit [Nonempty I.subscheme] in
theorem kernel_minus : LinearMap.ker (minusBoundary I hd q hq) = diagonal I := by
  ext c
  change -(connecting (I^q) ((valuesEquiv I q hq hd).symm c)) = 0 ↔ ∃ b : ℂ, c = fun _ => b
  rw [neg_eq_zero,connecting_zero]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,by rw [← equiv_scalar I q hq hd b,hb,LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,by rw [← equiv_scalar I q hq hd b,LinearEquiv.symm_apply_apply]⟩

theorem surj_minus : Function.Surjective (minusBoundary I hd q hq) := by
  intro a
  obtain ⟨s,hs⟩ := connecting_surj (I^q) (dim_pos I hd) (-a)
  refine ⟨valuesEquiv I q hq hd s,?_⟩
  change -connecting (I^q) ((valuesEquiv I q hq hd).symm _) = a
  rw [LinearEquiv.symm_apply_apply,hs,neg_neg]

def obstructionIso : idealH1 (I^q) ≃ₗ[ℂ] Classes I :=
  ((minusBoundary I hd q hq).quotKerEquivOfSurjective (surj_minus I hd q hq)).symm.trans
    (Submodule.quotEquivOfEq _ _ (kernel_minus I hd q hq))

theorem sign (s : Sec (I^q)) :
    obstructionIso I hd q hq (-(connecting (I^q) s)) =
      classOf I (valuesEquiv I q hq hd s) := by
  apply (obstructionIso I hd q hq).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change -(connecting (I^q) s) = -(connecting (I^q) ((valuesEquiv I q hq hd).symm (valuesEquiv I q hq hd s)))
  rw [LinearEquiv.symm_apply_apply]

end NcCubic.Paper.Lifting

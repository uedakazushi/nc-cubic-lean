/- Restriction to the reduced centre and values on components. -/
module
public import NcCubic.LiftingThickening

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open Geometry.AffineSmoothness
attribute [local instance] connected_open
variable {n : ℕ} (I : (P n).IdealSheafData)

abbrev Constants := _root_.ConnectedComponents I.subscheme → ℂ

abbrev secAlg : Algebra ℂ (Sec I) := (scalar (projection I)).toAlgebra

attribute [local instance] secAlg

theorem const_inj (x : I.subscheme) :
    Function.Injective (coefficientMap (projection I) (piece x)) := by
  have : Nonempty (piece x) := ⟨⟨x,piece_mem x⟩⟩
  exact RingHom.injective _

theorem powers_le (q : ℕ) (hq : 1 ≤ q) : I^q ≤ I :=
  fun U => (I.ideal U).pow_le_self (Nat.ne_of_gt hq)

def underlying (q : ℕ) (hq : 1 ≤ q) : I.subscheme ≃ₜ (I^q).subscheme :=
  (inclusion (powers_le I q hq)).isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective
    (surj_incl _ (I.support_pow q (Nat.ne_of_gt hq)))

variable (q : ℕ) (hq : 1 ≤ q)

def HasValues (s : Sec (I^q)) (c : Constants I) : Prop :=
  ∀ x : I.subscheme, atOpen (piece (underlying I q hq x)) s =
    coefficientMap (projection (I^q)) (piece (underlying I q hq x)) (c (ConnectedComponents.mk x))

theorem value_unique {s : Sec (I^q)} {c d : Constants I}
    (hc : HasValues I q hq s c) (hd : HasValues I q hq s d) : c = d := by
  funext i
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  exact const_inj _ _ ((hc x).symm.trans (hd x))

theorem values_unique {s t : Sec (I^q)} {c : Constants I}
    (hs : HasValues I q hq s c) (ht : HasValues I q hq t c) : s = t := by
  apply section_ext _ piece_cover
  intro y
  obtain ⟨x,rfl⟩ := (underlying I q hq).surjective y
  exact (hs x).trans (ht x).symm

theorem values_exist (c : Constants I) : ∃ s : Sec (I^q), HasValues I q hq s c := by
  let e := underlying I q hq
  obtain ⟨s,hs,_⟩ := constants (projection (I^q)) (c ∘ e.symm.continuous.connectedComponentsMap)
  refine ⟨s,fun x => ?_⟩
  have h := hs (e x)
  change _ = coefficientMap _ _ (c (ConnectedComponents.mk (e.symm (e x)))) at h
  rw [e.symm_apply_apply] at h
  exact h

def fromValues : Constants I →ₗ[ℂ] Sec (I^q) where
  toFun c := (values_exist I q hq c).choose
  map_add' c d := by
    apply values_unique I q hq (values_exist I q hq (c+d)).choose_spec
    intro x
    rw [map_add,(values_exist I q hq c).choose_spec x,(values_exist I q hq d).choose_spec x,
      Pi.add_apply,map_add]
  map_smul' b c := by
    apply values_unique I q hq (values_exist I q hq (b • c)).choose_spec
    intro x
    rw [RingHom.id_apply,Algebra.smul_def,map_mul,(values_exist I q hq c).choose_spec x,
      Pi.smul_apply,smul_eq_mul,map_mul]
    rfl

variable [Smooth (projection I)] (hd : Positive I)

include hd in
theorem fromValues_bijective : Function.Bijective (fromValues I q hq) := by
  constructor
  · intro c d h
    have hc : HasValues I q hq (fromValues I q hq c) c := (values_exist I q hq c).choose_spec
    rw [h] at hc
    exact value_unique I q hq hc (values_exist I q hq d).choose_spec
  · intro s
    obtain ⟨c,hc⟩ := (functions I hd q hq s).values
    refine ⟨c ∘ (underlying I q hq).continuous.connectedComponentsMap, ?_⟩
    exact values_unique I q hq (values_exist I q hq _).choose_spec (fun x => hc _)

def valuesEquiv : Sec (I^q) ≃ₗ[ℂ] Constants I :=
  (LinearEquiv.ofBijective _ (fromValues_bijective I q hq hd)).symm

theorem equiv_spec (s : Sec (I^q)) :
    HasValues I q hq s (valuesEquiv I q hq hd s) := by
  have h : HasValues I q hq
      ((valuesEquiv I q hq hd).symm (valuesEquiv I q hq hd s)) (valuesEquiv I q hq hd s) :=
    (values_exist I q hq _).choose_spec
  rwa [LinearEquiv.symm_apply_apply] at h

theorem equiv_scalar (b : ℂ) :
    valuesEquiv I q hq hd (scalar (projection (I^q)) b) = fun _ => b :=
  value_unique I q hq (equiv_spec I q hq hd _) (fun _ => rfl)

end NcCubic.Paper.Lifting

/- The complete affine coefficient space with the ternary restrictions
fixed. Its direction space consists of all cubics vanishing at u = 0. -/
module

public import NcCubic.PaperZeroCIFamily
public import NcCubic.PaperSupport

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial CriticalCover Parametric
open BlockRank (Potentials Poly)
open PlaneGradient (restrict total)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ}

def variations (k m : ℕ) : Submodule ℂ (Potentials k m) where
  carrier := {v | ∀ s, (v s).IsHomogeneous 3 ∧ restrict (v s) = 0}
  zero_mem' := fun s => ⟨isHomogeneous_zero _ _ _, by simp [restrict]⟩
  add_mem' := by
    intro u v hu hv s
    refine ⟨(hu s).1.add (hv s).1,?_⟩
    have he := (hu s).2
    have he' := (hv s).2
    simp only [restrict] at he he'
    simp only [Pi.add_apply,restrict,map_add,he,he',zero_add]
  smul_mem' := by
    intro c v hv s
    refine ⟨(homogeneousSubmodule _ ℂ 3).smul_mem c (hv s).1,?_⟩
    have he := (hv s).2
    simp only [restrict] at he
    simp only [Pi.smul_apply,restrict,map_smul,he,smul_zero]

theorem variation_finite (k m : ℕ) : Module.Finite ℂ (variations k m) := by
  let H := homogeneousSubmodule (Fin 3 ⊕ Fin m) ℂ 3
  have : Module.Finite ℂ H := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let u : variations k m →ₗ[ℂ] Fin k → H :=
    { toFun := fun v s => ⟨v.val s,(v.property s).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective u
  intro v w h
  exact Subtype.ext (funext fun s => congrArg Subtype.val (congrFun h s))

attribute [local instance] variation_finite

abbrev Coeff (k m : ℕ) := Fin (Module.finrank ℂ (variations k m))

def basis (k m : ℕ) : Module.Basis (Coeff k m) ℂ (variations k m) :=
  Module.finBasis ℂ _

def family (f : Potentials k m) := point (basis k m) f

theorem family_range {f : Potentials k m} (h : SmoothPlanes f) :
    Set.range (family f) =
      {g | (∀ s, (g s).IsHomogeneous 3) ∧ (∀ s, restrict (g s) = restrict (f s))} := by
  rw [family,point_range]
  ext g
  change (∀ s, (g s - f s).IsHomogeneous 3 ∧ restrict (g s - f s) = 0) ↔ _
  simp only [Set.mem_ofPred_eq,restrict,map_sub,sub_eq_zero]
  constructor
  · intro hv
    refine ⟨fun s => ?_,fun s => (hv s).2⟩
    simpa using (hv s).1.add (h.1 s)
  · rintro ⟨hg,he⟩ s
    exact ⟨(hg s).sub (h.1 s),he s⟩

theorem family_planes {f : Potentials k m} (h : SmoothPlanes f) (p : Coeff k m → ℂ) :
    SmoothPlanes (family f p) := by
  have hf := (family_range h) ▸ (show family f p ∈ Set.range (family f) from ⟨p,rfl⟩)
  refine ⟨hf.1,fun s => ?_⟩
  unfold SmoothPlane
  rw [hf.2 s]
  exact h.2 s

def blockMap (s : Fin k) (i : Fin 3) : Potentials k m →ₗ[ℂ] BlockPoly m :=
  (pderiv (.inl i)).toLinearMap.comp (LinearMap.proj s)

def totalMap (k m : ℕ) : Potentials k m →ₗ[ℂ] Poly k m where
  toFun := total
  map_add' u v := by simp [total,Finset.sum_add_distrib]
  map_smul' c v := by simp [total,Finset.smul_sum]

def gradMap (i : Fin k × Fin 3) : Potentials k m →ₗ[ℂ] Poly k m :=
  (pderiv (.inl i)).toLinearMap.comp (totalMap k m)

def zMap : (Fin k × Fin 3) ⊕ Unit → Potentials k m →ₗ[ℂ] Poly k m :=
  Sum.elim gradMap (fun _ => totalMap k m)

end NcCubic.Paper.ResidualZero

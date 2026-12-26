/- The bivectors on the two projective tangent spaces. We verify their
sharp maps on arbitrary covectors before taking their exterior powers. -/
module
public import NcCubic.PaperLogVolumeIdentity
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank Module ExteriorAlgebra
variable {k m : ℕ}
set_option backward.isDefEq.respectTransparency false

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def bivector (p : Fin k → Fin 2 → V) := ∑ s, ιMulti ℂ 2 (p s)

def pairSharp (p : Fin k → Fin 2 → V) (φ : Dual ℂ V) :=
  (∑ s, φ (p s 0) • p s 1) - ∑ s, φ (p s 1) • p s 0

theorem map_bivector (L : V →ₗ[ℂ] W) (p : Fin k → Fin 2 → V) :
    ExteriorAlgebra.map L (bivector p) = bivector (fun s => L ∘ p s) := by
  simp only [bivector, map_sum, ExteriorAlgebra.map_apply_ιMulti]

theorem map_pairSharp (L : V →ₗ[ℂ] W) (p : Fin k → Fin 2 → V) (φ : Dual ℂ W) :
    L (pairSharp p (L.dualMap φ)) = pairSharp (fun s => L ∘ p s) φ := by
  simp [pairSharp]

end

abbrev ProjectiveTangent (x : Space k m) := Space k m ⧸ ℂ ∙ x

def ambientPair (F : Poly k m) (x : Space k m) (s : Fin k) : Fin 2 → ProjectiveTangent x :=
  (ℂ ∙ x).mkQ ∘ blockPair m (grad F x) s

theorem ambientSharp_pairSharp (F : Poly k m) (x : Space k m)
    (φ : Dual ℂ (ProjectiveTangent x)) :
    ambientSharp F x φ = pairSharp (ambientPair F x) φ := by
  rw [ambientSharp,ProjectiveRank.quotientSharp, LinearMap.comp_apply, LinearMap.comp_apply,
    sharp_eq_pairs]
  exact map_pairSharp (ℂ ∙ x).mkQ (blockPair m (grad F x)) φ

theorem pair_tangent (F : Poly k m) (x : Space k m) (s : Fin k) (i : Fin 2) :
    blockPair m (grad F x) s i ∈ (differential F x).ker := by
  rw [LinearMap.mem_ker, differential,blockPair,form_embed]
  let f := frame (grad F x s)
  change f.pair i ⬝ᵥ grad F x s = 0
  fin_cases i
  · have h := dot_self_cross (f.pair 0) (f.pair 1)
    rw [f.cross] at h
    exact h
  · have h := dot_cross_self (f.pair 0) (f.pair 1)
    rw [f.cross] at h
    exact h

def restrictedPair (F : Poly k m) (x : Space k m) (s : Fin k) (i : Fin 2) : tangent F x :=
  ⟨ambientPair F x s i, _,pair_tangent F x s i,rfl⟩

theorem restrictedSharp_pairSharp (F : Poly k m) (x : Space k m)
    (φ : Dual ℂ (tangent F x)) :
    restrictedSharp F x φ = pairSharp (restrictedPair F x) φ := by
  let W := tangent F x
  let ψ := Subspace.dualLift W φ
  apply W.injective_subtype
  change ambientSharp F x ψ = _
  rw [ambientSharp_pairSharp]
  have he : W.subtype.dualMap ψ = φ := by
    ext u
    exact Subspace.dualLift_of_mem u.property
  rw [← he,map_pairSharp]
  rfl

theorem projective_bivector (F : Poly k m) (x : Space k m) :
    ExteriorAlgebra.map (ℂ ∙ x).mkQ (blockTensor m (grad F x)) =
      bivector (ambientPair F x) :=
  map_bivector _ (blockPair m (grad F x))

theorem restricted_bivector (F : Poly k m) (x : Space k m) :
    ExteriorAlgebra.map (tangent F x).subtype (bivector (restrictedPair F x)) =
      bivector (ambientPair F x) := by
  rw [map_bivector]
  rfl

end NcCubic.Paper.Log

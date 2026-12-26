/- Simultaneous generic smoothness on the full space of potentials with
the ternary restrictions fixed. The same open also gives smooth X. -/
module

public import NcCubic.PaperZeroCIRank
public import NcCubic.PaperZeroCIIntersection

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry CriticalCover
open Parametric (general_rank)
open BlockRank (Potentials Poly)
open PlaneGradient (total total_homogeneous)
open Geometry.CanonicalHypersurface (equationIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

theorem block_smooth (s : Fin k)
    (hg : ProjectiveCondition (fun i => blockMap s i f)) :
    Smooth (structureMap (blockIdeal h s)) :=
  projective_smooth _ _ rfl (fun i => ⟨2,(block_quadrics (h.1 s) (h.2 s)).1 i⟩) hg

theorem delta_smooth (hg : ProjectiveCondition (fun i => gradMap i f)) :
    Smooth (structureMap (deltaIdeal h)) :=
  projective_smooth _ _ rfl (fun i => ⟨2,(total_quadrics h).1 i⟩) hg

theorem z_map_eq (f : Potentials k m) :
    (fun i => zMap i f) = Sum.elim (allGrad f) (fun _ : Unit => total f) := by
  funext i
  cases i <;> rfl

theorem z_smooth (hg : ProjectiveCondition (fun i => zMap i f)) :
    Smooth (structureMap (zIdeal h)) := by
  refine projective_smooth _ _ ?_ ?_ hg
  · rw [zIdeal_eq,z_map_eq,Set.Sum.elim_range,Ideal.span_union,Set.range_const]
    rfl
  · rintro (i | _)
    · exact ⟨2,(total_quadrics h).1 i⟩
    · exact ⟨3,total_homogeneous f h.1⟩

include h in
theorem isolated_of_rank (hg : ProjectiveCondition (fun i => zMap i f)) :
    Degeneracy.Isolated (total f) := by
  intro x hx
  by_contra hne
  have hp : ∃ a, aeval x (X a : Poly k m) ≠ 0 := by
    by_contra! hn
    exact hne (funext fun a => by simpa using hn a)
  have hφ (i) : aeval x (pderiv i (total f)) = 0 := hx i
  have hF : aeval x (total f) = 0 := by
    have he := congrArg (aeval x) (total_homogeneous f h.1).sum_X_mul_pderiv
    simp only [map_sum,map_mul,hφ,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  have hz (i) : aeval x (zMap i f) = 0 := by
    rcases i with (i | _)
    · exact hφ (.inl i)
    · exact hF
  let c : (Fin k × Fin 3) ⊕ Unit → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  have he := hg ℂ (aeval x) hp hz c (by
    intro a
    simp only [Fintype.sum_sum_type,c,Sum.elim_inl,zero_mul,Finset.sum_const_zero,
      zero_add,Fintype.sum_unique,Sum.elim_inr,one_mul]
    exact hφ a) (.inr ())
  exact one_ne_zero he

theorem total_smooth (hi : Degeneracy.Isolated (total f)) :
    Smooth (structureMap (equationIdeal (total f) (total_homogeneous f h.1))) := by
  refine projective_smooth (fun _ : Unit => total f) _ ?_
    (fun _ => ⟨3,total_homogeneous f h.1⟩) ?_
  · rw [Set.range_const]; rfl
  rintro L _ _ φ ⟨a,ha⟩ _ c hc i
  by_contra hn
  apply ha
  apply vertex (total_homogeneous f h.1) hi φ.toRingHom
  intro j
  have he : c i * φ (pderiv j (total f)) = 0 := by simpa using hc j
  exact (mul_eq_zero.mp he).resolve_left hn

def SmoothData : Prop :=
  (∀ s, Smooth (structureMap (blockIdeal h s))) ∧
  Smooth (structureMap (deltaIdeal h)) ∧
  Smooth (structureMap (zIdeal h)) ∧
  Smooth (structureMap (equationIdeal (total f) (total_homogeneous f h.1))) ∧
  Degeneracy.Isolated (total f)

theorem general (hk : 0 < k) :
    Generally (fun p => SmoothData (family_planes h p)) := by
  have hb := Generally.all (P := fun s p =>
      ProjectiveCondition (fun i => blockMap s i (family f p)))
    (fun s => general_rank (basis k m) f (blockMap s) (block_rank h s))
  have hd := general_rank (basis k m) f gradMap (delta_rank h)
  have hz := general_rank (basis k m) f zMap (z_rank h hk)
  refine (hb.and (hd.and hz)).mono ?_
  rintro p ⟨hs,hg,hz⟩
  have hf := family_planes h p
  have hi := isolated_of_rank hf hz
  exact ⟨fun s => block_smooth hf s (hs s),delta_smooth hf hg,z_smooth hf hz,
    total_smooth hf hi,hi⟩

end NcCubic.Paper.ResidualZero

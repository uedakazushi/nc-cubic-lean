/- The forward direction of the component calculation. For a Poisson
tensor in block form each coordinate occurs in at most one active
block. We assign unused coordinates to an arbitrary active block. -/
module

public import NcCubic.PaperFermatEquation
public import NcCubic.PaperFermatClosed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open Module
open JacobiRestriction (parameter)
open JacobiEquations (parametersEquiv)

variable {N k m : ℕ} {P : Trivector N}
    {b : Basis (BlockIndex k m) ℂ (CoordinateSpace N)}

theorem assignment_exists (hJ : Poisson P) (hb : HasBlockTrivector P b)
    (hk : 1 ≤ k) :
    ∃ f : Fin N → Fin k, ∀ i s a, b (.inl (s,a)) i ≠ 0 → f i = s := by
  suffices h : ∀ i, ∃ s, ∀ t a, b (.inl (t,a)) i ≠ 0 → s = t from Classical.axiomOfChoice h
  intro i
  by_cases h : ∃ s a, b (.inl (s,a)) i ≠ 0
  · obtain ⟨s,a,hsa⟩ := h
    refine ⟨s,?_⟩
    intro t c htc
    by_contra hst
    exact mul_ne_zero hsa htc (disjoint_support hJ hb hst a c i)
  · push Not at h
    exact ⟨⟨0,hk⟩,fun t a h' => False.elim (h' (h t a))⟩

theorem assignment_large (f : Fin N → Fin k)
    (hf : ∀ i s a, b (.inl (s,a)) i ≠ 0 → f i = s) (s : Fin k) :
    3 ≤ (fibre f s).card := by
  let v := fun a : Fin 3 => b (.inl (s,a))
  have hv : LinearIndependent ℂ v :=
    b.linearIndependent.comp (fun a : Fin 3 => Sum.inl (s,a))
      (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))
  let w := fun a : Fin 3 => fun i : fibre f s => v a i.val
  have hw : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    apply Fintype.linearIndependent_iff.mp hv c _ a
    funext i
    by_cases hi : f i = s
    · have he := congrFun hc ⟨i,(mem_fibre f s i).mpr hi⟩
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,w] using he
    · have hz (j : Fin 3) : v j i = 0 := by
        by_contra hn
        exact hi (hf i s j hn)
      simp [Finset.sum_apply,hz]
  simpa only [Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using
    hw.fintype_card_le_finrank

theorem frames_assignment (hb : HasBlockTrivector P b)
    (f : Fin N → Fin k) (hf : ∀ i s a, b (.inl (s,a)) i ≠ 0 → f i = s)
    (h : ∀ s, 3 ≤ (fibre f s).card) :
    ∃ v : Frame N ℂ, parameter (frames (ofAssignment f h) v) = P := by
  let v : Frame N ℂ := fun a i => b (.inl (f i,a)) i
  have hm (s : Fin k) : mask (ofAssignment f h) (assignmentEquiv f h s) v =
      fun a => b (.inl (s,a)) := by
    funext a i
    by_cases hi : f i = s
    · simp [v,mask,owner_assignment,hi]
    · have hz : b (.inl (s,a)) i = 0 := by
        by_contra hn
        exact hi (hf i s a hn)
      simp [mask,owner_assignment,hi,hz]
  refine ⟨v,?_⟩
  have he := (hasBlockTrivector_iff_exterior P b).mp hb
  rw [parameter,frames,Equiv.apply_symm_apply,← LinearEquiv.eq_symm_apply,he,
    ← Equiv.sum_comp (assignmentEquiv f h)]
  simp only [hm]

theorem parameter_injective : Function.Injective (parameter (N := N)) := fun _ _ h =>
  (parametersEquiv N ℂ ℂ).injective ((exteriorTrivectorEquiv N).injective h)

theorem zero_frames (ρ : Partition N) : parameter (frames ρ (0 : Frame N ℂ)) = 0 := by
  have hz (B : Part ρ) : mask ρ B (0 : Frame N ℂ) = 0 := by funext a i; simp [mask]
  rw [parameter,frames,Equiv.apply_symm_apply]
  simp [hz]

/-- Every complex point of the Jacobi zero scheme lies on the
indicated product of cones for some partition. -/
theorem point_cover (hN : 5 ≤ N) (x : Param N →ₐ[ℂ] ℂ)
    (hx : poissonIdeal N ≤ RingHom.ker x.toRingHom) :
    ∃ ρ : Partition N, coneIdeal ρ ≤ RingHom.ker x.toRingHom := by
  by_cases h0 : parameter x = 0
  · let ρ := onePart (N := N) (by omega)
    exact ⟨ρ,(closed_image ρ x).mpr ⟨0,parameter_injective ((zero_frames ρ).trans h0.symm)⟩⟩
  have hJ := (point_iff x).mp hx
  obtain ⟨k,m,hk,_,b,_,_,hb,_⟩ := (theorem113_affine N hN (cubic N) (parameter x)
    (cubic_ne (by omega)) (homogeneous N) (isolated N) h0).mp hJ
  obtain ⟨f,hf⟩ := assignment_exists hJ hb hk
  have h := assignment_large f hf
  obtain ⟨v,hv⟩ := frames_assignment hb f hf h
  exact ⟨ofAssignment f h,(closed_image _ x).mpr ⟨v,parameter_injective hv⟩⟩

end NcCubic.Paper.Fermat

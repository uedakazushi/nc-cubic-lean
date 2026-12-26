/- Complete an arbitrary frame by standard coordinate vectors.  Thus
only finitely many complements need be used in the parameter count. -/
module
public import NcCubic.PaperNormal

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open Module Submodule

variable {N m : ℕ} {ι : Type} [Fintype ι]

theorem extend (v : ι → CoordinateSpace N) (hv : LinearIndependent ℂ v)
    (hn : N = Fintype.card ι + m) :
    ∃ (b : Basis (ι ⊕ Fin m) ℂ (CoordinateSpace N)) (w : Fin m → Fin N),
      (∀ i, b (.inl i) = v i) ∧ ∀ j, b (.inr j) = Pi.basisFun ℂ _ (w j) := by
  classical
  let u : ι ⊕ Fin N → CoordinateSpace N := Sum.elim v (Pi.basisFun ℂ _)
  let s : Set (ι ⊕ Fin N) := Set.range Sum.inl
  have hs : LinearIndepOn ℂ u s := (linearIndepOn_range_iff Sum.inl_injective _).mpr hv
  let t := hs.extend (Set.subset_univ s)
  have ht : LinearIndepOn ℂ u t := hs.linearIndepOn_extend _
  have hsp : ⊤ ≤ span ℂ (Set.range fun i : t => u i.val) := by
    have he : (Set.range fun i : t => u i.val) = u '' t := by ext; simp
    rw [he,show span ℂ (u '' t) = _ from hs.span_image_extend_eq_span_image (Set.subset_univ s),
      Set.image_univ,← (Pi.basisFun ℂ (Fin N)).span_eq]
    exact span_mono (Set.range_subset_iff.mpr fun i => ⟨.inr i,rfl⟩)
  let b : Basis t ℂ (CoordinateSpace N) := Basis.mk ht hsp
  let W := {i : Fin N // Sum.inr i ∈ t}
  let f : ι ⊕ W → ↥t := Sum.elim
    (fun i => ⟨.inl i,hs.subset_extend _ (Set.mem_range_self i)⟩)
    (fun i => ⟨.inr i.val,i.property⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) h <;> simp [f,Subtype.ext_iff] at h
      · exact congrArg Sum.inl h
      · exact congrArg Sum.inr (Subtype.ext h)
    · rintro ⟨a|a,ha⟩
      · exact ⟨.inl a,rfl⟩
      · exact ⟨.inr ⟨a,ha⟩,rfl⟩
  have hw : Fintype.card (Fin m) = Fintype.card W := by
    have hdim := (finrank_eq_card_basis b).trans (Fintype.card_congr (Equiv.ofBijective f hf)).symm
    simp only [CoordinateSpace,Module.finrank_pi,Fintype.card_fin,Fintype.card_sum] at hdim ⊢
    omega
  let r := Fintype.equivOfCardEq hw
  let e := (Equiv.sumCongr (Equiv.refl ι) r).trans (Equiv.ofBijective f hf)
  refine ⟨b.reindex e.symm,fun j => (r j).val, ?_, ?_⟩
  · intro i
    rw [Basis.reindex_apply]
    exact Basis.mk_apply _ _ _
  · intro i
    rw [Basis.reindex_apply]
    exact Basis.mk_apply _ _ _

theorem one_block {F : CubicPolynomial N} (hF : F.IsHomogeneous 3) (hn : 3 ≤ N)
    (v : Fin 3 → CoordinateSpace N) (hp : exteriorPower.ιMulti ℂ 3 v ≠ 0) :
    ∃ D : BlockData F, D.k = 1 ∧ D.volume = exteriorPower.ιMulti ℂ 3 v := by
  have hv : LinearIndependent ℂ v := by
    by_contra h
    exact hp ((exteriorPower.ιMulti ℂ 3).map_linearDependent v h)
  have hw : LinearIndependent ℂ (fun i : Fin 1 × Fin 3 => v i.2) :=
    hv.comp Prod.snd (fun _ _ h => Prod.ext (Subsingleton.elim _ _) h)
  obtain ⟨b,_,hb,_⟩ := extend _ hw (m := N-3) (by simp; omega)
  obtain ⟨f,hf,he⟩ := PolynomialBlocks.decomposition_of_mixed_derivatives
    (by decide : 1 ≤ 1) _ (BlockHessian.homogeneous_in_basis hF b)
      (fun s t h => (h (Subsingleton.elim _ _)).elim)
  refine ⟨⟨1,N-3,le_rfl,by omega,b,f,hf,he⟩,rfl,?_⟩
  simp [BlockData.volume,hb]

end NcCubic.Paper.Generic

/- A finite complex exact at the middle term modulo every maximal
ideal is exact there over the base. A Cayley-Hamilton argument avoids
assuming that any syzygy module is finitely generated. -/
module
public import NcCubic.PaperFamilyDeterminant

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open Matrix
variable {ι τ A : Type*} [Fintype ι] [Fintype τ] [CommRing A]

theorem exact_of_fibres (M : Matrix τ ι A) (S : Submodule A (ι → A))
    (hs : ∀ y ∈ S, M *ᵥ y = 0)
    (hlift : ∀ (I : Ideal A), I.IsMaximal → ∀ v : ι → A ⧸ I,
      (M.map (Ideal.Quotient.mk I)) *ᵥ v = 0 →
        ∃ y ∈ S, (Ideal.Quotient.mk I) ∘ y = v)
    (x : ι → A) (hx : M *ᵥ x = 0) : x ∈ S := by
  classical
  by_contra h
  let L := (LinearMap.id : A →ₗ[A] A).smulRight x
  let J : Ideal A := S.comap L
  have hj : J ≠ ⊤ := by
    intro he
    have h1 : (1 : A) ∈ J := J.eq_top_iff_one.mp he
    exact h (by simpa only [J,Submodule.mem_comap,L,LinearMap.smulRight_apply,
      LinearMap.id_apply,one_smul] using h1)
  obtain ⟨I,hI,hJI⟩ := Ideal.exists_le_maximal J hj
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  obtain ⟨D,hD⟩ := generalized_inverse (M.map f)
  let P := 1 - D * M.map f
  have ht (i : ι) : M.map f *ᵥ (fun j => P j i) = 0 := by
    funext j
    exact congrArg (fun T => T j i) hD
  choose v hv hv' using fun i => hlift I hI _ (ht i)
  let U := Matrix.of (fun j i => v i j)
  have hU : U.map f = P := Matrix.ext (fun i j => congrFun (hv' j) i)
  choose d hd using fun i j => Ideal.Quotient.mk_surjective (I:=I) (D i j)
  let V := Matrix.of d
  have hV : V.map f = D := Matrix.ext hd
  let T := U + V * M
  have hdet : f T.det = 1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    have hm : T.map f = 1 := by
      rw [show T = U + V * M from rfl,Matrix.map_add _ (_root_.map_add f),Matrix.map_mul,hU,hV]
      exact sub_add_cancel _ _
    rw [hm,det_one]
  have hT (y : ι → A) (hy : M *ᵥ y = 0) : T *ᵥ y ∈ S := by
    have he : U *ᵥ y = ∑ i, y i • v i := by
      funext j
      simp only [U,mulVec,dotProduct,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,mul_comm]
    rw [show T = U + V * M from rfl,add_mulVec,← mulVec_mulVec,hy,mulVec_zero,add_zero,he]
    exact S.sum_mem (fun i _ => S.smul_mem _ (hv i))
  have hh : T.det ∈ J := det_mem_of_stable S T (fun y hy => hT y (hs y hy)) x (hT x hx)
  exact one_ne_zero (hdet.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hJI hh)))

end NcCubic.Paper.Family

/- A finite pairwise disjoint union of closed subschemes is their
coproduct over the ambient scheme. The point and stalk argument extends
the binary case of StacksFrontier, Morphisms.CoproductImmersion. -/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {ι : Type u} [Finite ι] {T : Scheme.{u}} {Y : ι → Scheme.{u}}

theorem closedImmersion_desc (g : ∀ i, Y i ⟶ T) [∀ i, IsClosedImmersion (g i)]
    (hd : Pairwise fun i j => Disjoint (Set.range (g i)) (Set.range (g j))) :
    IsClosedImmersion (Sigma.desc g) := by
  have hs : SurjectiveOnStalks (Sigma.desc g) := by
    refine IsZariskiLocalAtSource.of_openCover (sigmaOpenCover Y) ?_
    change ∀ i : ι, SurjectiveOnStalks (Sigma.ι Y i ≫ Sigma.desc g)
    intro i
    rw [Sigma.ι_comp_desc]
    infer_instance
  have he (i : ι) (x : Y i) : Sigma.desc g (Sigma.ι Y i x) = g i x :=
    congrArg (fun f : Y i ⟶ T => f x) (Sigma.ι_comp_desc g i)
  refine {isClosedEmbedding := ?_}
  rw [Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨(Sigma.desc g).continuous,?_,?_⟩
  · intro p q hpq
    obtain ⟨⟨i,x⟩,rfl⟩ := (sigmaMk Y).surjective p
    obtain ⟨⟨j,y⟩,rfl⟩ := (sigmaMk Y).surjective q
    rw [sigmaMk_mk, sigmaMk_mk, he, he] at hpq
    obtain rfl : i = j := by
      by_contra hn
      exact Set.disjoint_iff_forall_ne.mp (hd hn) ⟨x,rfl⟩ ⟨y,rfl⟩ hpq
    rw [(g i).isClosedEmbedding.injective hpq]
  · intro S hS
    have heq : Sigma.desc g '' S = ⋃ i, g i '' (Sigma.ι Y i ⁻¹' S) := by
      ext t
      constructor
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨⟨i,x⟩,rfl⟩ := (sigmaMk Y).surjective p
        rw [sigmaMk_mk] at hp ⊢
        exact Set.mem_iUnion.mpr ⟨i,x,hp,(he i x).symm⟩
      · intro ht
        obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp ht
        exact ⟨_,hx,he i x⟩
    rw [heq]
    exact isClosed_iUnion_of_finite fun i =>
      (g i).isClosedEmbedding.isClosedMap _ (hS.preimage (Sigma.ι Y i).continuous)

variable (D : T.IdealSheafData) (B : ι → T.IdealSheafData)

/-- The isomorphism commutes with the specified embeddings into T. -/
def Splits : Prop :=
  ∃ e : (∐ fun i => (B i).subscheme) ≅ D.subscheme,
    e.hom ≫ D.subschemeι = Sigma.desc (fun i => (B i).subschemeι)

theorem splits (heq : D = ⨅ i, B i) (hd : Pairwise fun i j => B i ⊔ B j = ⊤) :
    Splits D B := by
  let g := fun i => (B i).subschemeι
  have hc : IsClosedImmersion (Sigma.desc g) := by
    apply closedImmersion_desc
    intro i j hij
    dsimp [g]
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι]
    rw [Set.disjoint_iff_inter_eq_empty]
    have h : B i ⊔ B j = ⊤ := hd hij
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_sup] at h
    exact congrArg (fun S : TopologicalSpace.Closeds T => (S : Set T)) h
  have hker : D.subschemeι.ker = (Sigma.desc g).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, heq,
      ← Scheme.Hom.iInf_ker_openCover_map_comp (Sigma.desc g)
        (sigmaOpenCover fun i => (B i).subscheme)]
    change _ = ⨅ i, (Sigma.ι _ i ≫ Sigma.desc g).ker
    simp [g]
  have hi := IsClosedImmersion.isIso_lift _ _ hker
  exact ⟨asIso (IsClosedImmersion.lift D.subschemeι (Sigma.desc g) hker.le),
    IsClosedImmersion.lift_fac _ _ _⟩

end NcCubic.Paper.DegeneracySupport

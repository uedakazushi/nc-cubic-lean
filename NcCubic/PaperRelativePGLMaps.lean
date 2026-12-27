/- The two projectivization morphisms, obtained by descent from
affine test schemes. They commute with forgetting the tensor. -/
module
public import NcCubic.PaperRelativePGLPairCommon
public import NcCubic.PaperRelativePGLGluing

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
variable {N : ℕ} [NeZero N] (hN : 0 < N)

theorem exists_baseMap :
    ∃ p : BaseSpace hN ⟶ Cubics N, ∀ (T : Over Base) [IsAffine T.left] (x : T ⟶ BaseSpace hN),
      x ≫ p = baseTarget hN (readBase hN x) := by
  refine of_affine (S := BaseSpace hN) (Y := Cubics N)
    (fun _ _ x => baseTarget hN (readBase hN x)) ?_
  intro T D _ _ i x
  rw [baseTarget_natural,readBase_natural]

theorem exists_pairMap :
    ∃ p : Total hN ⟶ Pairs N, ∀ (T : Over Base) [IsAffine T.left] (x : T ⟶ Total hN),
      x ≫ p = pairTarget hN (readPair hN x) :=
  of_affine (S := Total hN) (Y := Pairs N) (fun _ _ x => pairTarget hN (readPair hN x))
    (fun _ _ _ _ i x => pairTarget_natural hN _ i _ (readPair_natural hN i x))

def baseMap : BaseSpace hN ⟶ Cubics N := (exists_baseMap hN).choose
def pairMap : Total hN ⟶ Pairs N := (exists_pairMap hN).choose

theorem baseMap_apply {T : Over Base} [IsAffine T.left] (x : T ⟶ BaseSpace hN) :
    x ≫ baseMap hN = baseTarget hN (readBase hN x) := (exists_baseMap hN).choose_spec T x

theorem pairMap_apply {T : Over Base} [IsAffine T.left] (x : T ⟶ Total hN) :
    x ≫ pairMap hN = pairTarget hN (readPair hN x) := (exists_pairMap hN).choose_spec T x

theorem forget_eq :
    pairMap hN ≫ forgetPairs N = RelativeScheme.projection hN ≫ baseMap hN := by
  apply test_ext
  intro T _ _ i
  rw [← Category.assoc,← Category.assoc,baseMap_apply,pairMap_apply,pairTarget_forget]
  rfl

end NcCubic.Paper.RelativePGL

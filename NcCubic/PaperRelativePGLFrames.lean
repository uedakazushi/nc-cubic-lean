/- Affine test objects of the smooth atlases are exactly the local
generators with, respectively without, Jacobi-compatible tensors.
All identifications are natural in the test scheme. -/
module
public import NcCubic.PaperRelativePGLComparison
public import NcCubic.PaperRelativePGLScheme
public import NcCubic.PaperRelativeSchemeStable

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme RelativeAction Family
variable {N : ℕ} [NeZero N] (hN : 0 < N) {T D : Over Base} [IsAffine T.left] [IsAffine D.left]

abbrev Framed (N : ℕ) (A : Type) [CommRing A] :=
  {x : Representative N A // Jacobi x.equation.form x.tensor}

def readBase (x : T ⟶ BaseSpace hN) : Equation N (Global T) :=
  let F := valueCubic N T (x ≫ baseInc hN)
  ⟨F.val,F.property,(smooth_iff hN _).mp ((through_iff _ _).mp ⟨x,rfl⟩)⟩

theorem readBase_bijective (T : Over Base) [IsAffine T.left] :
    Function.Bijective (readBase hN (T := T)) := by
  constructor
  · intro x y h
    apply (cancel_mono (baseInc hN)).mp
    apply (valueCubic N T).injective
    exact Subtype.ext (congrArg Equation.form h)
  · intro F
    let f := (valueCubic N T).symm ⟨F.form,F.homogeneous⟩
    have hf : valueCubic N T f = ⟨F.form,F.homogeneous⟩ := Equiv.apply_symm_apply _ _
    obtain ⟨x,hx⟩ := (through_iff (smoothOpen hN) f).mpr ((smooth_iff hN f).mpr
      (by rw [hf]; exact F.smooth))
    exact ⟨x,Equation.ext (by change (valueCubic N T (x ≫ baseInc hN)).val = _
                              rw [show x ≫ baseInc hN = f from hx,hf])⟩

theorem readBase_natural (f : D ⟶ T) (x : T ⟶ BaseSpace hN) :
    readBase hN (f ≫ x) = (readBase hN x).base (pull f).toRingHom := by
  apply Equation.ext
  change (valueCubic N D ((f ≫ x) ≫ baseInc hN)).val = _
  rw [Category.assoc]
  exact congrArg Subtype.val ((cubics N).map_comp f (x ≫ baseInc hN))

theorem compatible (x : T ⟶ Total hN) :
    (readBase hN (x ≫ RelativeScheme.projection hN)).form =
      (valuePair N T (x ≫ totalInc hN)).val.1.val := by
  change (valueCubic N T ((x ≫ RelativeScheme.projection hN) ≫ baseInc hN)).val = _
  rw [Category.assoc,projection_inc,← Category.assoc,value_forget]

def readPair (x : T ⟶ Total hN) : Framed N (Global T) :=
  let y := valuePair N T (x ≫ totalInc hN)
  ⟨⟨readBase hN (x ≫ RelativeScheme.projection hN),y.val.2⟩,by
    change Jacobi (readBase hN _).form y.val.2
    rw [compatible]
    exact y.property⟩

theorem readPair_bijective (T : Over Base) [IsAffine T.left] :
    Function.Bijective (readPair hN (T := T)) := by
  constructor
  · intro x y h
    apply (cancel_mono (totalInc hN)).mp
    apply (valuePair N T).injective
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (congrArg (fun z => z.val.tensor) h)
    rw [← compatible,← compatible]
    exact congrArg (fun z => z.val.equation.form) h
  · rintro ⟨⟨F,P⟩,hp⟩
    let y : Couple N (Global T) := ⟨(⟨F.form,F.homogeneous⟩,P),hp⟩
    let f := (valuePair N T).symm y
    have hf : valuePair N T f = y := Equiv.apply_symm_apply _ _
    have hr : Set.range (f ≫ forgetPair N).left ⊆ smoothOpen hN := by
      rw [RelativeScheme.smooth_iff,value_forget,hf]
      exact F.smooth
    obtain ⟨x,hx⟩ := (through_iff (X := PairSpace N) (pairOpen hN) f).mpr
      (fun _ ⟨t,ht⟩ => ht ▸ hr ⟨t,rfl⟩)
    have he : valuePair N T (x ≫ totalInc hN) = y := by
      rw [show x ≫ totalInc hN = f from hx,hf]
    refine ⟨x,Subtype.ext (Representative.ext (Equation.ext ?_) ?_)⟩
    · change (readBase hN _).form = F.form
      rw [compatible,he]
    · exact congrArg (fun z => z.val.2) he

theorem readPair_natural (f : D ⟶ T) (x : T ⟶ Total hN) :
    (readPair hN (f ≫ x)).val = (readPair hN x).val.base (pull f).toRingHom := by
  apply Representative.ext
  · change readBase hN ((f ≫ x) ≫ RelativeScheme.projection hN) = _
    rw [Category.assoc,readBase_natural]
    rfl
  · change (valuePair N D ((f ≫ x) ≫ totalInc hN)).val.2 = _
    rw [Category.assoc]
    exact congrArg (fun z => z.val.2) ((pairs N).map_comp f (x ≫ totalInc hN))

end NcCubic.Paper.RelativePGL

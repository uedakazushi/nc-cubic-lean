/- Compatible derivations on the actual affine open basis give genuine global
sections of the tangent sheaf. No smoothness or normality is used in descent. -/
module
public import NcCubic.PaperToricWedge
public import NcCubic.Geometry.AffineTangent
public import NcCubic.Geometry.LocalHomFamily
public import NcCubic.Geometry.SheafBiderivationPairing

@[expose] public noncomputable section
namespace NcCubic.Paper.VectorFields
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}

theorem affine_ext {U : X.Opens} {a b : Γ(X,U)}
    (h : ∀ V : X.affineOpens, ∀ hV : V.val ≤ U, X.presheaf.map (homOfLE hV).op a =
      X.presheaf.map (homOfLE hV).op b) : a = b := by
  apply X.sheaf.eq_of_locally_eq' (fun V : {V : X.affineOpens // V.val ≤ U} => V.val.val)
    U (fun V => homOfLE V.property) (affineOpenBasis_cover U)
  exact fun V => h V.val V.property

theorem fields_ext {D E : Fields f} (h : ∀ U : X.affineOpens, ∀ a : Γ(X,U.val),
    act D U.val a = act E U.val a) : D = E := by
  let F : TopCat.Sheaf Ab X := ⟨(tangentSheaf f).presheaf,(tangentSheaf f).isSheaf⟩
  apply F.eq_of_locally_eq' (fun V : {V : X.affineOpens // V.val ≤ ⊤} => V.val.val)
    ⊤ (fun V => homOfLE V.property) (affineOpenBasis_cover ⊤)
  intro V
  let : Algebra ℂ Γ(X,V.val.val) := (AffineSmoothness.coefficientMap f V.val.val).toAlgebra
  apply (affineTangentDerivationEquiv f V.val.val V.val.property).injective
  rw [affineTangentDerivationEquiv_apply,affineTangentDerivationEquiv_apply]
  exact Derivation.ext (h V.val)

abbrev Der (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) :=
  letI : Algebra ℂ Γ(X,U) := (AffineSmoothness.coefficientMap f U).toAlgebra
  Derivation ℂ Γ(X,U) Γ(X,U)

structure AffineField (f : X ⟶ Spec (CommRingCat.of ℂ)) where
  d : ∀ U : X.affineOpens, Der f U.val
  natural (U V : X.affineOpens) (h : V.val ≤ U.val) (a : Γ(X,U.val)) :
    X.presheaf.map (homOfLE h).op (d U a) = d V (X.presheaf.map (homOfLE h).op a)

namespace AffineField
variable (D : AffineField f)

def linear (U : X.affineOpens) :
    Γ(Scheme.Hom.relativeDifferentials f,U.val) →ₗ[Γ(X,U.val)] Γ(X,U.val) := by
  letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  exact (D.d U).liftKaehlerDifferential.comp
    (affineCotangentSectionsEquiv f U.val U.property).toLinearMap

theorem linear_d (U : X.affineOpens) (a : Γ(X,U.val)) :
    D.linear U ((Scheme.Hom.universalRelativeDerivation f).d a) = D.d U a := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  change (D.d U).liftKaehlerDifferential (affineCotangentSectionsEquiv f U.val U.property
    ((Scheme.Hom.universalRelativeDerivation f).d a)) = _
  rw [affineCotangentSectionsEquiv_d,Derivation.liftKaehlerDifferential_comp_D]

theorem linear_res (U V : X.affineOpens) (h : V.val ≤ U.val)
    (a : Γ(Scheme.Hom.relativeDifferentials f,U.val)) :
    X.presheaf.map (homOfLE h).op (D.linear U a) = D.linear V
      ((Scheme.Hom.relativeDifferentials f).presheaf.map (homOfLE h).op a) := by
  let M := Scheme.Hom.relativeDifferentials f
  have hmem : a ∈ Submodule.span (M := Γ(M,U.val)) Γ(X,U.val)
      (Set.range (fun b : Γ(X,U.val) =>
        ((Scheme.Hom.universalRelativeDerivation f).d b : Γ(M,U.val)))) := by
    rw [affineCotangentSections_span_d f U.val U.property]
    exact Submodule.mem_top
  have hs (r : Γ(X,U.val)) (v : Γ(M,U.val)) :
      M.presheaf.map (homOfLE h).op (r • v) =
        X.presheaf.map (homOfLE h).op r • M.presheaf.map (homOfLE h).op v :=
    M.map_smul (homOfLE h) r v
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    have hd : M.presheaf.map (homOfLE h).op ((Scheme.Hom.universalRelativeDerivation f).d b) =
        (Scheme.Hom.universalRelativeDerivation f).d (X.presheaf.map (homOfLE h).op b) :=
      ((Scheme.Hom.universalRelativeDerivation f).d_map (homOfLE h).op b).symm
    rw [D.linear_d,hd,D.linear_d,D.natural]
  | zero => simp only [map_zero]
  | add p q _ _ hp hq => simp only [map_add,hp,hq]
  | smul r p _ hp => rw [hs]; simp only [map_smul,smul_eq_mul,map_mul,hp]; rfl

private theorem res_comp {U V W : X.Opens} (h : W ≤ V) (k : V ≤ U) (a : Γ(X,U)) :
    X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE k).op a) =
      X.presheaf.map (homOfLE (h.trans k)).op a := by
  rw [← ConcreteCategory.comp_apply,← X.presheaf.map_comp]
  rfl

private theorem mres_comp {U V W : X.Opens} (h : W ≤ V) (k : V ≤ U)
    (M : X.Modules) (a : Γ(M,U)) :
    M.presheaf.map (homOfLE h).op (M.presheaf.map (homOfLE k).op a) =
      M.presheaf.map (homOfLE (h.trans k)).op a := by
  rw [← ConcreteCategory.comp_apply,← M.presheaf.map_comp]
  rfl

theorem exists_glue (U : X.Opens) (a : Γ(Scheme.Hom.relativeDifferentials f,U)) :
    ∃ c : Γ(X,U), ∀ V : X.affineOpens, ∀ hV : V.val ≤ U,
      X.presheaf.map (homOfLE hV).op c =
        D.linear V ((Scheme.Hom.relativeDifferentials f).presheaf.map (homOfLE hV).op a) := by
  let M := Scheme.Hom.relativeDifferentials f
  have hg := X.sheaf.existsUnique_gluing' (fun V : {V : X.affineOpens // V.val ≤ U} => V.val.val)
    U (fun V => homOfLE V.property) (affineOpenBasis_cover U)
    (fun V => D.linear V.val (M.presheaf.map (homOfLE V.property).op a))
  have hc : TopCat.Presheaf.IsCompatible X.presheaf
      (fun V : {V : X.affineOpens // V.val ≤ U} => V.val.val)
      (fun V => D.linear V.val (M.presheaf.map (homOfLE V.property).op a)) := by
    intro V W
    apply affine_ext
    intro T hT
    refine (res_comp hT inf_le_left _).trans (Eq.trans ?_ (res_comp hT inf_le_right _).symm)
    rw [D.linear_res V.val T,D.linear_res W.val T,mres_comp,mres_comp]
  obtain ⟨c,hc⟩ := (hg hc).exists
  exact ⟨c, fun V hV => hc ⟨V,hV⟩⟩

def glue (U : X.Opens) (a : Γ(Scheme.Hom.relativeDifferentials f,U)) : Γ(X,U) :=
  (D.exists_glue U a).choose

theorem glue_res (U : X.Opens) (a : Γ(Scheme.Hom.relativeDifferentials f,U))
    (V : X.affineOpens) (h : V.val ≤ U) :
    X.presheaf.map (homOfLE h).op (D.glue U a) =
      D.linear V ((Scheme.Hom.relativeDifferentials f).presheaf.map (homOfLE h).op a) :=
  (D.exists_glue U a).choose_spec V h

def field : Fields f :=
  localHomOfFamily (Scheme.Hom.relativeDifferentials f)
    (SheafOfModules.unit (structureSheaf X.sheaf)) ⊤ (fun U _ => D.glue U)
    (by
      intro U _ a b
      apply affine_ext
      intro V h
      simp only [D.glue_res,map_add])
    (by
      intro U _ r a
      change D.glue U (r • a) = r * D.glue U a
      apply affine_ext
      intro V h
      have hs : (Scheme.Hom.relativeDifferentials f).presheaf.map (homOfLE h).op (r • a) =
          X.presheaf.map (homOfLE h).op r •
            (Scheme.Hom.relativeDifferentials f).presheaf.map (homOfLE h).op a :=
        (Scheme.Hom.relativeDifferentials f).map_smul (homOfLE h) r a
      simp only [D.glue_res,hs,map_smul,smul_eq_mul,map_mul])
    (by
      intro V U h _ a
      change D.glue V _ = X.presheaf.map (homOfLE h).op (D.glue U a)
      apply affine_ext
      intro W k
      simp only [res_comp,D.glue_res,mres_comp])

theorem act_field (U : X.affineOpens) (a : Γ(X,U.val)) :
    act D.field U.val a = D.d U a := by
  change D.glue U.val ((Scheme.Hom.universalRelativeDerivation f).d a) = _
  refine (affine_ext ?_).trans (D.linear_d U a)
  intro V h
  rw [D.glue_res,D.linear_res]

end AffineField
end NcCubic.Paper.VectorFields

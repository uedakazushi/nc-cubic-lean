/- On an integral scheme the action of a derivation on a nonempty
affine open determines its action on every open. -/
module
public import NcCubic.PaperToricDimension
public import NcCubic.PaperToricFields
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public noncomputable section
namespace NcCubic.Paper.VectorFields
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} [IsIntegral X] {f : X ⟶ Spec (CommRingCat.of ℂ)}

theorem germ_res {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (a : Γ(X,U)) :
    (X.germToFunctionField V).hom (X.presheaf.map (homOfLE h).op a) =
      (X.germToFunctionField U).hom a :=
  X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) _ a

theorem fraction_on_inter (U : X.affineOpens) [Nonempty U.val] (V : X.Opens)
    [Nonempty V] [Nonempty (U.val ⊓ V : X.Opens)] (a : Γ(X,V)) :
    ∃ b c : Γ(X,U.val), c ≠ 0 ∧
      X.presheaf.map (homOfLE (show U.val ⊓ V ≤ V from inf_le_right)).op a *
        X.presheaf.map (homOfLE inf_le_left).op c =
        X.presheaf.map (homOfLE inf_le_left).op b := by
  let : IsFractionRing Γ(X,U.val) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U.val U.property
  obtain ⟨b,c,hc,he⟩ := IsFractionRing.div_surjective Γ(X,U.val) ((X.germToFunctionField V).hom a)
  have hc' := nonZeroDivisors.ne_zero hc
  have hc'' : algebraMap Γ(X,U.val) X.functionField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc'
  refine ⟨b,c,hc',?_⟩
  apply X.germToFunctionField_injective (U.val ⊓ V)
  rw [map_mul,germ_res,germ_res,germ_res]
  exact ((div_eq_iff hc'').mp he).symm

theorem derivation_ext (U : X.affineOpens) [Nonempty U.val]
    (d : ∀ V : X.Opens, Derivation ℤ Γ(X,V) Γ(X,V))
    (res : ∀ {V W : X.Opens} (h : W ≤ V) (a : Γ(X,V)),
      X.presheaf.map (homOfLE h).op (d V a) = d W (X.presheaf.map (homOfLE h).op a))
    (hz : ∀ a, d U.val a = 0) (V : X.Opens) (a : Γ(X,V)) : d V a = 0 := by
  by_cases hV : Nonempty V
  · let W := U.val ⊓ V
    have : Nonempty W := by
      obtain ⟨x,hx⟩ := nonempty_preirreducible_inter U.val.isOpen V.isOpen
        (by simpa using ‹Nonempty U.val›) (by simpa using hV)
      exact ⟨⟨x,hx⟩⟩
    obtain ⟨b,c,hc,he⟩ := fraction_on_inter U V a
    have hb (x : Γ(X,U.val)) :
        d W (X.presheaf.map (homOfLE (show W ≤ U.val from inf_le_left)).op x) = 0 := by
      rw [← res,hz,map_zero]
    have ht := congrArg (d W) he
    rw [Derivation.leibniz,hb,hb,smul_zero,zero_add,smul_eq_mul] at ht
    have hm := map_injective_of_isIntegral X (homOfLE (show W ≤ U.val from inf_le_left))
    apply map_injective_of_isIntegral X (homOfLE (show W ≤ V from inf_le_right))
    rw [res,map_zero]
    exact (mul_eq_zero.mp ht).resolve_left ((map_ne_zero_iff _ hm).mpr hc)
  · have h : V = ⊥ := by
      apply le_bot_iff.mp
      exact fun x hx => (hV ⟨⟨x,hx⟩⟩).elim
    subst V
    exact Subsingleton.elim _ _

theorem commute_on_dense (U : X.affineOpens) [Nonempty U.val] (D E : Fields f)
    (h : ∀ a, act D U.val (act E U.val a) = act E U.val (act D U.val a))
    (V : X.Opens) (a : Γ(X,V)) :
    act D V (act E V a) = act E V (act D V a) := by
  apply sub_eq_zero.mp
  apply derivation_ext U (fun W => ⁅act D W,act E W⁆) _ _ V a
  · intro V W k b
    simp only [Derivation.commutator_apply,map_sub,restrict]
  · intro b
    exact sub_eq_zero.mpr (h b)

end NcCubic.Paper.VectorFields

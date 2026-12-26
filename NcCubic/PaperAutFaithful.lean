/- Faithfulness over every complex algebra, checked on the pieces
of its spectrum corresponding to the finite constant group. -/
module
public import NcCubic.PaperAutFibres

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Constant
open AlgebraicGeometry CategoryTheory Family
open ProjectiveAut (group constant constant_comp constant_eval)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section
variable {G A : Type} [DecidableEq G] [CommRing A] [Algebra ℂ A]

abbrev indicator (i : G) : G → ℂ := Pi.single i 1

theorem indicator_mul (i : G) (a : G → ℂ) :
    indicator i * a = indicator i * algebraMap ℂ (G → ℂ) (a i) := by
  funext j
  by_cases hj : j = i
  · subst j; rfl
  · simp [indicator,hj]

def evaluation (A : Type) [CommRing A] [Algebra ℂ A] (i : G) : (G → ℂ) →ₐ[ℂ] A :=
  (Algebra.ofId ℂ A).comp (Pi.evalAlgHom ℂ (fun _ => ℂ) i)

theorem eval_of_indicator (x : (G → ℂ) →ₐ[ℂ] A) (i : G) (hx : x (indicator i) = 1) :
    x = evaluation A i := by
  apply AlgHom.ext
  intro a
  have h := congrArg x (indicator_mul i a)
  rw [map_mul,map_mul,hx,one_mul,one_mul,x.commutes] at h
  exact h

theorem indicator_quotient (x : (G → ℂ) →ₐ[ℂ] A) (i : G) (hx : x (indicator i) ≠ 0) :
    ∃ J : Ideal A, Nontrivial (A ⧸ J) ∧ (Ideal.Quotient.mkₐ ℂ J).comp x = evaluation (A ⧸ J) i := by
  let u := x (indicator i)
  have hu : u * u = u := by
    dsimp [u]
    rw [← map_mul,indicator_mul]
    simp [indicator]
  let J : Ideal A := Ideal.span {u - 1}
  have hne : Ideal.Quotient.mk J u ≠ 0 := by
    intro h
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have he := congrArg (u * ·) ht
    rw [hu,← mul_assoc,mul_sub,hu,mul_one,sub_self,zero_mul] at he
    exact hx he
  refine ⟨J,⟨⟨_,_,hne⟩⟩,eval_of_indicator _ _ ?_⟩
  change Ideal.Quotient.mk J u = 1
  apply sub_eq_zero.mp
  rw [← map_one (Ideal.Quotient.mk J),← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem eval_of_other_zero [Finite G] (x : (G → ℂ) →ₐ[ℂ] A) (i : G)
    (h : ∀ j, j ≠ i → x (indicator j) = 0) : x = evaluation A i := by
  let := Fintype.ofFinite G
  have ht : ∑ j : G, indicator j = 1 := by
    funext k
    simp [Finset.sum_apply,indicator,Pi.single_apply]
  apply eval_of_indicator
  have he := congrArg x ht
  rw [map_sum,map_one,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => h j hj)] at he
  exact he
end

variable {n : ℕ} (F : Equation (n+1) ℂ) (A : Type) [CommRing A] [Algebra ℂ A]

theorem constant_value (g : group F) :
    (constant F (Nat.succ_pos n) A (evaluation A g)).val =
      Matrix.ProjGenLinGroup.map (algebraMap ℂ A) g.val := by
  rw [evaluation,constant_comp,constant_eval]
  rfl

theorem constant_action (g : group F) :
    fromLabels F (evaluation A g) = change F (source F A) (algebraMap ℂ A) rfl (action F g) := by
  rw [fromLabels,action_change]
  apply congrArg (action _)
  exact Subtype.ext ((constant_value F A g).trans (groupChange_val _ _ _ _ _).symm)

theorem base_faithful [Nontrivial A] (hN : 2 ≤ n+1) (φ : Aut (over F))
    (h : change F (source F A) (algebraMap ℂ A) rfl φ = 1) : φ = 1 := by
  have he := change_transport F (source F A) (algebraMap ℂ A) rfl φ
  rw [h,arrow_one,Category.id_comp] at he
  obtain ⟨x⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  apply point_ext F hN
  intro p
  have hx := congrArg (constantPoint F A p ≫ ·) he
  change constantPoint F A p ≫ proj F A = constantPoint F A p ≫ proj F A ≫ arrow F φ at hx
  rw [← Category.assoc _ (proj F A),constantPoint_proj,Category.assoc] at hx
  have hxe := congrArg (fun q : Spec (CommRingCat.of A) ⟶ F.hypersurface => q x) hx
  rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply (toComplex A),
    show toComplex A x = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _] at hxe
  rw [arrow_one,Category.comp_id]
  exact hxe.symm

theorem faithful (hN : 3 ≤ n+1) : Function.Injective (action (source F A)) := by
  classical
  have : Finite (group F) := ProjectiveAut.finite_group F (by omega)
  apply (injective_iff_map_eq_one _).mpr
  intro p hp
  obtain ⟨x,rfl⟩ := (constant F (Nat.succ_pos n) A).surjective p
  change fromLabels F x = 1 at hp
  have he : x = evaluation A (1 : group F) := by
    apply eval_of_other_zero
    intro g hg
    by_contra ht
    obtain ⟨J,hn,hx⟩ := indicator_quotient x g ht
    have hh := extend_fromLabels F x (Ideal.Quotient.mkₐ ℂ J)
    rw [hp,map_one,hx,constant_action] at hh
    apply hg
    have h' := base_faithful F (A ⧸ J) (by omega) (action F g) hh.symm
    exact (LinearAction.faithful F hN) (h'.trans (map_one _).symm)
  rw [he]
  apply Subtype.ext
  rw [constant_value]
  exact map_one _

end NcCubic.Paper.SchemeAut.Constant

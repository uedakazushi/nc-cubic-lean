/- Projective volume contraction. The radial vector is already a slot of
the volume, so replacing any lifted tangent vector by another lift leaves
the contraction unchanged. -/
module
public import NcCubic.PaperLogProjective
public import NcCubic.PaperLogIndices

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank Module ExteriorAlgebra
variable {k m : ℕ}

theorem radial_congr {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (A : V [⋀^I]→ₗ[ℂ] ℂ) (x : V) (v w : I → V) (j : I) (hv : v j = x) (hw : w j = x)
    (h : ∀ i, v i - w i ∈ ℂ ∙ x) : A v = A w := by
  classical
  suffices hh : ∀ s : Finset I, A (s.piecewise v w) = A w by simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.piecewise_insert]
    by_cases hij : i = j
    · subst i
      rw [show v j = (s.piecewise v w) j by simp [hi,hv,hw], Function.update_eq_self, ih]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h i)
    have he : v i = (s.piecewise v w) i + a • x := by simp [hi,ha]
    have hz : A (Function.update (s.piecewise v w) i x) = 0 := by
      apply A.map_eq_zero_of_eq _ _ hij
      by_cases hj : j ∈ s <;> simp [Ne.symm hij, hj, hv,hw]
    rw [he, A.map_update_add, Function.update_eq_self,A.map_update_smul,hz,smul_zero,add_zero,ih]

theorem contractVolume_pairs (p : Fin k → Fin 2 → Space k m) (v : Base k m → Space k m) :
    contractVolume v ((bivector p)^k) = (k.factorial : ℂ) *
      volume k m (Sum.elim (fun i : PairIndex k => p i.1 i.2) v) := by
  rw [bivector,power,map_nsmul,contractVolume,evaluateExterior_apply,
    AlternatingMap.domDomCongr_apply,fixRight_apply,nsmul_eq_mul]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

/-- L lifts projective tangent classes to ambient vectors. -/
abbrev Lift (x : Space k m) := ProjectiveTangent x →ₗ[ℂ] Space k m

theorem exists_lift (x : Space k m) :
    ∃ L : Lift x, Function.RightInverse L (ℂ ∙ x).mkQ := by
  obtain ⟨L,hL⟩ := (ℂ ∙ x).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (ℂ ∙ x).mkQ_surjective)
  exact ⟨L,fun y => LinearMap.congr_fun hL y⟩

theorem volume_lift {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (x : Space k m) (v : Base k m → Space k m) (hv : ∃ i, v i = x)
    (L : Lift x) (hL : Function.RightInverse L (ℂ ∙ x).mkQ) :
    contractVolume v (ExteriorAlgebra.map L ((bivector (ambientPair F x))^k)) =
      (k.factorial : ℂ) * dWedge (system f) x v := by
  rw [← volume_identity hsum, map_pow, map_bivector, contractVolume_pairs, contractVolume_power]
  obtain ⟨i,hi⟩ := hv
  congr 1
  apply radial_congr _ x _ _ (.inr i) hi hi
  rintro (⟨s,j⟩|l)
  · exact (Submodule.Quotient.eq (ℂ ∙ x)).mp (hL (ambientPair F x s j))
  · simp

/-- Euler insertion into the affine volume yields the stated twisted
form, now evaluated on the projective tangent quotient. -/
theorem projective_volume {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    {I : Type} [Fintype I] [DecidableEq I] (e : Unit ⊕ I ≃ Base k m)
    (x : Space k m) (v : I → Space k m) (L : Lift x)
    (hL : Function.RightInverse L (ℂ ∙ x).mkQ) :
    contractVolume (cons x v ∘ e.symm)
      (ExteriorAlgebra.map L ((bivector (ambientPair F x))^k)) =
      (k.factorial : ℂ) * quotientForm (system f ∘ e) x (fun i => (ℂ ∙ x).mkQ (v i)) := by
  rw [volume_lift hsum x _ ⟨e (.inl ()),by simp⟩ L hL,quotientForm_apply,
    contracted,insertFirst_apply,dWedge_reindex]

end NcCubic.Paper.Log

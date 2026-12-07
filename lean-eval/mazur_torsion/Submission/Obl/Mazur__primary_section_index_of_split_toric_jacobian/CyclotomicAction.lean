import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LocalTorsor
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open scoped TensorProduct
open AddMonoidAlgebra
universe u
noncomputable section
abbrev RootRing (A : Type u) [CommRing A] (n : ℕ) := AddMonoidAlgebra A (ZMod n)
variable {R A D : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing D] [Algebra R D] {n : ℕ} [NeZero n]
private def powers (t : rootsOfUnity n D) : Multiplicative (ZMod n) →* Dˣ :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom _ (Additive.ofMul t.val), by
    change t.val^(n : ℤ) = 1
    rw [zpow_natCast]
    exact t.prop⟩)
omit [NeZero n] in
private theorem powers_one (t : rootsOfUnity n D) :
    powers t (Multiplicative.ofAdd 1) = t.val := by
  change Additive.toMul (ZMod.lift (A := Additive Dˣ) n _ (1 : ZMod n)) = _
  rw [← Int.cast_one (R := ZMod n), ZMod.lift_coe]
  simp [zmultiplesHom_apply]
/-- The universal root on the group algebra of the cyclic group. -/
def universalRoot (A : Type u) [CommRing A] (n : ℕ) [NeZero n] : rootsOfUnity n (RootRing A n) :=
  rootsOfUnity.mkOfPowEq (single (1 : ZMod n) (1 : A)) (by rw [single_pow]; simp [one_def])
/-- Evaluate a function of a coefficient point and a root of unity. -/
def evaluateRoot (x : A →ₐ[R] D) (t : rootsOfUnity n D) : RootRing A n →ₐ[R] D :=
  liftNCAlgHom x ((Units.coeHom D).comp (powers t)) fun _ _ ↦ .all ..
omit [NeZero n] in
private theorem evaluate_single (x : A →ₐ[R] D) (t : rootsOfUnity n D) (i : ZMod n) (a : A) :
    evaluateRoot x t (single i a) = x a * ↑(powers t (Multiplicative.ofAdd i)) :=
  liftNC_single _ _ _ _
omit [NeZero n] in
theorem evaluate_coeff (x : A →ₐ[R] D) (t : rootsOfUnity n D) (a : A) :
    evaluateRoot x t (single 0 a) = x a := by
  rw [evaluate_single]
  change x a * ↑(powers t 1) = _
  simp
omit [NeZero n] in
theorem evaluate_generator (x : A →ₐ[R] D) (t : rootsOfUnity n D) :
    evaluateRoot x t (single 1 1) = t.val.val := by
  rw [evaluate_single, powers_one, map_one, one_mul]
theorem evaluate_universalRoot (x : A →ₐ[R] D) (t : rootsOfUnity n D) :
    restrictRootsOfUnity (evaluateRoot x t) n (universalRoot A n) = t :=
  Subtype.ext (Units.ext (evaluate_generator x t))
/-- Coefficients and the cyclic generator determine a map out of the group algebra. -/
theorem rootRing_ext {f g : RootRing A n →ₐ[R] D}
    (h0 : ∀ a, f (single 0 a) = g (single 0 a))
    (h1 : f (single 1 1) = g (single 1 1)) : f = g := by
  apply AddMonoidAlgebra.algHom_ext _ (AlgHom.ext h0)
  intro i
  have hi : (single i (1 : A)) = (single (1 : ZMod n) 1)^i.val := by
    rw [single_pow]
    simp
  rw [hi, map_pow, map_pow, h1]
/-- The intrinsic action on affine points of a cyclotomic torsor. Over a
test algebra whose fiber has a point, every other point is its translate
by a unique root of unity. -/
structure CyclotomicTorsor (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ) where
  translate {D : Type u} [CommRing D] [Algebra R D] :
    (A →ₐ[R] D) → rootsOfUnity n D → (A →ₐ[R] D)
  compose {D : Type u} [CommRing D] [Algebra R D] (x : A →ₐ[R] D) (s t : rootsOfUnity n D) :
    translate (translate x s) t = translate x (s*t)
  natural {D E : Type u} [CommRing D] [Algebra R D] [CommRing E] [Algebra R E]
    (f : D →ₐ[R] E) (x : A →ₐ[R] D) (t : rootsOfUnity n D) :
    f.comp (translate x t) = translate (f.comp x) (restrictRootsOfUnity f n t)
  transitive {D : Type u} [CommRing D] [Algebra R D] (x y : A →ₐ[R] D) :
    ∃! t : rootsOfUnity n D, translate x t = y
namespace CyclotomicTorsor
variable (T : CyclotomicTorsor R A n)
private abbrev coeffPoint : A →ₐ[R] RootRing A n := singleZeroAlgHom
/-- Pull a function back along translation of the universal point by the universal root. -/
def actionMap : A →ₐ[R] RootRing A n := T.translate coeffPoint (universalRoot A n)
theorem evaluate_action (x : A →ₐ[R] D) (t : rootsOfUnity n D) :
    (evaluateRoot x t).comp T.actionMap = T.translate x t := by
  rw [actionMap, T.natural, evaluate_universalRoot]
  congr 1
  ext a
  exact evaluate_coeff x t a
private abbrev leftPoint : A →ₐ[R] A ⊗[R] A :=
  Algebra.TensorProduct.includeLeft
private abbrev rightPoint : A →ₐ[R] A ⊗[R] A :=
  Algebra.TensorProduct.includeRight
private def toAction : A ⊗[R] A →ₐ[A] RootRing A n :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) T.actionMap fun _ _ ↦ .all ..
private theorem toAction_right (a : A) : T.toAction (1 ⊗ₜ[R] a) = T.actionMap a := by
  simp [toAction, ← AddMonoidAlgebra.one_def]
private theorem toAction_left (a : A) : T.toAction (a ⊗ₜ[R] 1) = single 0 a :=
  (T.toAction.commutes a).trans (by rfl)
private def ratio : rootsOfUnity n (A ⊗[R] A) :=
  (T.transitive leftPoint rightPoint).exists.choose
omit [NeZero n] in
private theorem ratio_spec : T.translate leftPoint T.ratio = rightPoint :=
  (T.transitive leftPoint rightPoint).exists.choose_spec
private def fromAction : RootRing A n →ₐ[A] A ⊗[R] A :=
  evaluateRoot (Algebra.ofId A _) T.ratio
private theorem fromAction_restrict : T.fromAction.restrictScalars R =
    evaluateRoot leftPoint T.ratio := by
  apply rootRing_ext
  · intro a
    change evaluateRoot (Algebra.ofId A (A ⊗[R] A)) T.ratio (single 0 a) = _
    rw [evaluate_coeff, evaluate_coeff]
    rfl
  · change evaluateRoot (Algebra.ofId A (A ⊗[R] A)) T.ratio (single 1 1) = _
    rw [evaluate_generator, evaluate_generator]
/-- On coordinate algebras this is the isomorphism sending a point and a
root of unity to the point and its translate. -/
def algebraEquiv : A ⊗[R] A ≃ₐ[A] RootRing A n := by
  refine AlgEquiv.ofAlgHom T.toAction T.fromAction ?_ ?_
  · apply rootRing_ext
    · intro a
      change T.toAction (evaluateRoot _ _ (single 0 a)) = single 0 a
      rw [evaluate_coeff]
      exact T.toAction_left a
    · change T.toAction (evaluateRoot _ _ (single 1 1)) = single 1 1
      rw [evaluate_generator]
      suffices eq : restrictRootsOfUnity T.toAction n T.ratio = universalRoot A n from
        congrArg (fun z : rootsOfUnity n (RootRing A n) ↦ z.val.val) eq
      apply (T.transitive coeffPoint T.actionMap).unique _ rfl
      have h := T.natural (T.toAction.restrictScalars R) leftPoint T.ratio
      rw [T.ratio_spec] at h
      have l : (T.toAction.restrictScalars R).comp leftPoint = coeffPoint := by
        exact AlgHom.ext (T.toAction_left)
      rw [l] at h
      exact h.symm.trans (AlgHom.ext (T.toAction_right))
  · apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim ..
    · apply AlgHom.ext
      intro a
      change T.fromAction (T.toAction (1 ⊗ₜ[R] a)) = 1 ⊗ₜ[R] a
      rw [T.toAction_right]
      have h := (T.evaluate_action leftPoint T.ratio).trans T.ratio_spec
      rw [← T.fromAction_restrict] at h
      exact DFunLike.congr_fun h a
theorem coaction_eq : coaction T.algebraEquiv = T.actionMap :=
  AlgHom.ext (T.toAction_right)
private def diagonal : RootRing A n →ₐ[R] RootRing (RootRing A n) n :=
  (curryAlgEquiv R).toAlgHom.comp (mapDomainAlgHom R A
    ((AddMonoidHom.id (ZMod n)).prod (AddMonoidHom.id (ZMod n))))
omit [NeZero n] in
private theorem diagonal_single (i : ZMod n) (a : A) :
    diagonal (R := R) (single i a) = single i (single i a) := by
  simp [diagonal]
omit [NeZero n] in
private theorem diagonal_coeff (z : RootRing A n) (i : ZMod n) :
    (diagonal (R := R) z).coeff i = single i (z.coeff i) := by
  classical
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, single_add]
  | single j a =>
    rw [diagonal_single]
    by_cases h : j = i
    · subst j; simp
    · simp [Ne.symm h]
private theorem coassociative :
    (mapAlgHom (ZMod n) T.actionMap).comp T.actionMap =
      (diagonal (R := R)).comp T.actionMap := by
  let U := RootRing A n
  let i : A →ₐ[R] U := coeffPoint
  let j : U →ₐ[R] RootRing U n := coeffPoint
  let F := mapAlgHom (ZMod n) T.actionMap
  let d := diagonal (R := R) (A := A) (n := n)
  let t := universalRoot A n
  let s := universalRoot U n
  have fi : F.comp i = j.comp T.actionMap := AlgHom.ext fun a ↦ mapAlgHom_single _ _ _
  have di : d.comp i = j.comp i := AlgHom.ext fun a ↦ diagonal_single _ _
  have ft : restrictRootsOfUnity F n t = s := by
    apply Subtype.ext
    apply Units.ext
    change F (single 1 1) = single 1 1
    rw [mapAlgHom_single, map_one]
  have dt : restrictRootsOfUnity d n t = restrictRootsOfUnity j n t * s := by
    apply Subtype.ext
    apply Units.ext
    change d (single 1 1) = single 0 (single 1 1) * single 1 1
    rw [diagonal_single, single_mul_single, zero_add, mul_one]
  change F.comp (T.translate i t) = d.comp (T.translate i t)
  rw [T.natural, T.natural, fi, di, ft, dt]
  change T.translate (j.comp (T.translate i t)) s = _
  rw [T.natural, T.compose]
/-- Coassociativity makes the coefficients of translation into homogeneous functions. -/
theorem homogeneous : HomogeneousCoefficients T.algebraEquiv := by
  intro a i
  rw [T.coaction_eq]
  have h := congrArg (fun f : A →ₐ[R] RootRing (RootRing A n) n ↦ (f a).coeff i)
    T.coassociative
  simpa only [AlgHom.comp_apply, coeff_mapAlgHom, diagonal_coeff] using h
/-- Every integral local μₙ-torsor has a unit with the tautological character.
Evaluating its nth power at any point recovers the same base unit. -/
theorem exists_eigenunit [IsLocalRing R] [Module.FaithfullyFlat R A] :
    ∃ (w : Aˣ) (u : Rˣ), w^n = Units.map (algebraMap R A).toMonoidHom u ∧
      ∀ {D : Type u} [CommRing D] [Algebra R D] (x : A →ₐ[R] D) (t : rootsOfUnity n D),
        T.translate x t w.val = x w.val * t.val.val := by
  obtain ⟨w, u, hw, hp⟩ := exists_kummer_unit T.algebraEquiv T.homogeneous
  refine ⟨w, u, hp, fun x t ↦ ?_⟩
  rw [T.coaction_eq] at hw
  rw [← T.evaluate_action, AlgHom.comp_apply, hw, evaluate_single, powers_one]
end CyclotomicTorsor
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer

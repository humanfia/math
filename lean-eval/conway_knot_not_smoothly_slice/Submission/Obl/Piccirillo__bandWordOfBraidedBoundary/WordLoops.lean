import Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.Configurations
import Submission.Lib.BraidBands.WordPermutation

namespace Submission.Obl.Piccirillo__bandWordOfBraidedBoundary

open Topology Set Filter Function Complex
open Submission.Lib.BraidBands Submission.Lib.BraidLee

open Submission.Lib.DiskMeridians (Conf standardConf standardPoint GeometricBraid crossingPoint)

theorem standard_injective (n : ℕ) : Injective (@standardPoint n) := by
  intro i j h
  apply Fin.ext
  simpa [standardPoint] using h

theorem crossing_continuous (k p : ℕ) : Continuous (fun t => crossingPoint k t p) := by
  delta crossingPoint
  split_ifs <;> fun_prop

theorem crossing_zero (k p : ℕ) : crossingPoint k 0 p = p := by
  simp [crossingPoint]

theorem crossing_one (k p : ℕ) :
    crossingPoint k 1 p = ((Equiv.swap k (k+1) p : ℕ) : ℂ) := by
  by_cases h : p = k
  · simp [crossingPoint, h]
  by_cases h' : p = k+1
  · simp [crossingPoint, h']
  simp [crossingPoint,h,h',Equiv.swap_apply_of_ne_of_ne]

theorem crossing_injective (k : ℕ) (t : unitInterval) : Injective (crossingPoint k t) := by
  rcases eq_or_lt_of_le t.property.1 with h | h
  · rw [← h, funext (crossing_zero k)]; exact Nat.cast_injective
  rcases eq_or_lt_of_le t.property.2 with h' | h'
  · rw [h']; simp only [funext (crossing_one k)]
    exact Nat.cast_injective.comp (Equiv.swap _ _).injective
  have ht : 0 < (t:ℝ)*(1-t) := mul_pos h (sub_pos.mpr h')
  have h0 : t ≠ 0 := fun e => by subst t; simp at h
  have h1 := (sub_pos.mpr h').ne'
  intro p q eq
  have hi := congrArg Complex.im eq
  have hr := congrArg Complex.re eq
  by_cases hp : p = k <;> by_cases hp' : p = k+1 <;>
    by_cases hq : q = k <;> by_cases hq' : q = k+1 <;>
    first | omega | (simp [crossingPoint,hp,hp',hq,hq',h0,h1] at hi hr)
  all_goals linarith

private theorem swap_std (n k : ℕ) (hk : 0 < k ∧ k < n) (i : Fin n) :
    Equiv.swap k (k+1) (i.val+1) =
      (letterPerm (Nat.zero_lt_of_lt hk.2) (k : ℤ) i).val + 1 := by
  rw [← endPos_single (g := (k : ℤ)) _ (by simpa using hk)]
  change _ = if i.val + 1 = k then k+1 else if i.val+1 = k+1 then k else i.val+1
  split_ifs with h h' <;> simp_all [Equiv.swap_apply_of_ne_of_ne]

/-- Labeled tracks of a positive elementary crossing, as an unordered configuration. -/
noncomputable def crossingConf (n k : ℕ) (t : unitInterval) : Conf n :=
  confOf (fun i => crossingPoint k t (i.val+1))
    ((crossing_injective k t).comp (fun _ _ h => Fin.ext (Nat.add_right_cancel h)))

theorem crossingConf_continuous (n k : ℕ) : Continuous (crossingConf n k) :=
  continuous_confOf _ (fun i => (crossing_continuous k (i.val+1)).comp continuous_subtype_val)

theorem crossingConf_zero (n k : ℕ) : crossingConf n k 0 = standardConf n := by
  apply conf_ext
  change (range fun i : Fin n => crossingPoint k 0 (i.val+1)) = range standardPoint
  simp only [crossing_zero]
  rfl

theorem crossingConf_one (n k : ℕ) (hk : 0 < k ∧ k < n) :
    crossingConf n k 1 = standardConf n := by
  apply conf_ext
  change range (fun i : Fin n => crossingPoint k 1 (i.val+1)) = range standardPoint
  simp_rw [crossing_one,swap_std n k hk]
  exact (letterPerm _ (k:ℤ)).surjective.range_comp standardPoint

noncomputable def positiveLoop (n k : ℕ) (hk : 0 < k ∧ k < n) :
    Path (standardConf n) (standardConf n) :=
  ⟨⟨crossingConf n k,crossingConf_continuous n k⟩,crossingConf_zero n k,crossingConf_one n k hk⟩

noncomputable def displayedLoops (n : ℕ) : Submission.Lib.DiskMeridians.PositiveLoops n where
  loop := positiveLoop n
  points := fun _ _ _ => rfl

noncomputable abbrev generator (n : ℕ) := (displayedLoops n).generator

theorem generator_neg (n : ℕ) (g : ℤ) : generator n (-g) = (generator n g)⁻¹ := by
  simp only [generator, Submission.Lib.DiskMeridians.PositiveLoops.generator, Int.natAbs_neg]
  split_ifs <;> simp_all <;> omega

noncomputable abbrev wordClass (n : ℕ) := (displayedLoops n).wordClass

theorem wordClass_append (n : ℕ) (w v : List ℤ) :
    wordClass n (w ++ v) = wordClass n w * wordClass n v := by simp [wordClass, Submission.Lib.DiskMeridians.PositiveLoops.wordClass]

theorem wordClass_inverse (n : ℕ) (w : List ℤ) :
    wordClass n (inverseWord w) = (wordClass n w)⁻¹ := by
  induction w with
  | nil => simp [inverseWord,wordClass,Submission.Lib.DiskMeridians.PositiveLoops.wordClass]
  | cons g w ih =>
    rw [inverseWord_cons, wordClass_append, ih]
    simp [wordClass, Submission.Lib.DiskMeridians.PositiveLoops.wordClass,generator_neg]

def markedFiberEquiv {n : ℕ} (K : Conf n) : (K.val : Set ℂ) ≃ forgetMark ⁻¹' {K} where
  toFun z := ⟨⟨(K,z.val),z.property⟩,rfl⟩
  invFun z := ⟨z.val.val.2, congrArg (fun s : Conf n => z.val.val.2 ∈ s.val)
    (z.property : z.val.val.1 = K) ▸ z.val.property⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))

noncomputable def standardLabel (n : ℕ) : Fin n ≃ forgetMark ⁻¹' {standardConf n} :=
  (Equiv.ofInjective standardPoint (standard_injective n)).trans (markedFiberEquiv (standardConf n))

noncomputable def transportPerm (n : ℕ) : GeometricBraid n →* Equiv.Perm (Fin n) :=
  (standardLabel n).symm.permCongrHom.toMonoidHom.comp (covering_forgetMark.monodromyPerm _)

theorem transport_positive (n k : ℕ) (hk : 0 < k ∧ k < n) :
    transportPerm n (.fromPath (.mk (positiveLoop n k hk))) =
      letterPerm (Nat.zero_lt_of_lt hk.2) (k : ℤ) := by
  ext i : 1
  let Γ : C(unitInterval, MarkedConf n) :=
    { toFun := fun t => ⟨(crossingConf n k t,crossingPoint k t (i.val+1)),mem_range_self i⟩
      continuous_toFun := ((crossingConf_continuous n k).prodMk
        ((crossing_continuous k _).comp continuous_subtype_val)).subtype_mk _ }
  have h0 : Γ 0 = ((standardLabel n i).val) := by
    apply Subtype.ext
    exact Prod.ext (crossingConf_zero n k) (crossing_zero k _)
  have h1 : Γ 1 = (standardLabel n (letterPerm (Nat.zero_lt_of_lt hk.2) (k:ℤ) i)).val := by
    apply Subtype.ext
    refine Prod.ext (crossingConf_one n k hk) ?_
    change crossingPoint k 1 (i.val+1) = _
    rw [crossing_one,swap_std n k hk]; rfl
  have h := covering_forgetMark.monodromy_eq_apply_one (γ := positiveLoop n k hk)
    (Γ := Γ) (e := standardLabel n i) rfl h0
  apply (standardLabel n).injective
  change standardLabel n ((standardLabel n).symm
    (covering_forgetMark.monodromy (.mk (positiveLoop n k hk)) (standardLabel n i))) = _
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (h.trans h1)

theorem transport_generator {n : ℕ} (hn : 0 < n) (g : ℤ) (hg : 0 < g.natAbs ∧ g.natAbs < n) :
    transportPerm n (generator n g) = letterPerm hn g := by
  rw [generator, Submission.Lib.DiskMeridians.PositiveLoops.generator, dite_eq_left hg]
  dsimp only [displayedLoops]
  have hperm : letterPerm hn (g.natAbs : ℤ) = letterPerm hn g := rfl
  split_ifs
  · exact (transport_positive n g.natAbs hg).trans hperm
  · rw [map_inv, transport_positive n g.natAbs hg, hperm, letterPerm_inv]

theorem transport_wordClass {n : ℕ} (hn : 0 < n) {w : List ℤ} (hw : WordValid n w) :
    transportPerm n (wordClass n w) = wordPerm hn w := by
  induction w with
  | nil => simp [wordClass, Submission.Lib.DiskMeridians.PositiveLoops.wordClass,wordPerm]
  | cons g w ih =>
    obtain ⟨hg,hw⟩ := wordValid_cons.mp hw
    change transportPerm n ((generator n g)⁻¹ * wordClass n w) = _
    rw [map_mul, map_inv, transport_generator hn g hg, letterPerm_inv, ih hw, wordPerm_cons]

theorem transport_band {n : ℕ} (hn : 0 < n) (B : Band) (hB : B.Valid n) :
    transportPerm n (wordClass n B.word) = Equiv.swap (B.ends hn).1 (B.ends hn).2 := by
  rw [transport_wordClass hn (band_word_valid.mpr hB), wordPerm_band]

end Submission.Obl.Piccirillo__bandWordOfBraidedBoundary

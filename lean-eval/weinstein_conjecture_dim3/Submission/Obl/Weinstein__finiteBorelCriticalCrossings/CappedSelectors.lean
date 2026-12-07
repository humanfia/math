import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.EntireRamp
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.RegularParameters

/-! The transported reference classes give an ordered array of spectral
levels. Each comparison trajectory uses the next ceiling at its target. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings.CappedSystem

open Set MeasureTheory ActionFiltration MorseFiltration RegularParameters
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains

def ceiling (W C : ℝ) (j : ℕ) := W+((j:ℝ)+3)*C

def reserve (W C : ℝ) (J : ℕ) := ceiling W C J + C

def Detected {X : Type*} [TopologicalSpace X] (A : ActionFiltration X) (k : ℕ) (c : ℝ) :=
  ∀ ε ∈ Ioc (0:ℝ) 1, ¬ExactPair (A.sublevel (c+ε)) (A.sublevel (c-ε)) (k+1)

variable {X : Type*} [TopologicalSpace X] (S : CappedSystem X)
  {Q : Type*} (sample : Q → unitInterval) (good : Set unitInterval)

structure SelectorArray (W C : ℝ) (J k : ℕ) where
  level : ℕ → Q → ℝ → ℝ
  mono : ∀ j ≤ J, ∀ q, Monotone (level j q)
  bound : ∀ j ≤ J, ∀ q t, -(W+C) ≤ level j q t ∧ level j q t ≤ W+C
  order : ∀ j < J, ∀ q t, level (j+1) q t ≤ level j q t
  detected : ∀ j < J, ∀ t ∈ good, ∀ q, Detected (S.filtration (t,sample q)) k (level j q t)
  crosses : ∀ j < J, ∀ t ∈ good, ∀ p q, ∃ x,
    S.Crosses (t,sample p) (t,sample q) (level j p t) (level (j+1) q t) x

theorem selector_array {W C : ℝ} (hc : 1 ≤ C) (hW : 0 ≤ W) (h : S.Costs C)
    (hG : ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ good)
    (J k : ℕ) (Z : ∀ t ∈ good, S.Reference (t,0) W (reserve W C J) k) :
    Nonempty (S.SelectorArray sample good W C J k) := by
  let G := times good
  let t (s : G) : unitInterval := ⟨s.val,times_subset good s.property⟩
  have reg (s : G) : t s ∈ good := by
    obtain ⟨y,hy,he⟩ := s.property
    exact (show y = t s from Subtype.ext he) ▸ hy
  let z (s : G) := Z (t s) (reg s)
  let p (s : G) (q : Q) : Parameter := (t s,sample q)
  let U := ceiling W C
  let f (j : ℕ) (q : Q) (s : G) := (S.filtration (p s q)).value (U j) ((z s).image (p s q))
  let l (j : ℕ) (q : Q) := extend (-(W+C)) (f j q)
  have monotop {j i : ℕ} (hji : j ≤ i) : U j ≤ U i := by
    dsimp [U,ceiling]
    gcongr
  have step (j : ℕ) : U (j+1) = U j + C := by simp [U,ceiling]; ring
  have low (j : ℕ) : W+(C+C) ≤ U j := by
    have h₀ := monotop (Nat.zero_le j)
    dsimp [U,ceiling] at h₀ ⊢
    push_cast at h₀
    linarith
  have hV : W+(C+C) ≤ reserve W C J := by
    change _ ≤ U J + C
    linarith [low J]
  have hret j (hj : j ≤ J) : U j+C ≤ reserve W C J := add_le_add_left (monotop hj) C
  have nref (s : G) (q : Q) : h.Near (t s,0) (p s q) := by simpa [Costs.Near,p] using h.pos
  have npair (s : G) (a b : Q) : h.Near (p s a) (p s b) := by simpa [Costs.Near,p] using h.pos
  have fb j (hj : j ≤ J) q s : -(W+C) ≤ f j q s ∧ f j q s ≤ W+C :=
    (z s).value_bounds h (nref s q) hV (hret _ hj)
  have nonemptyLevels (j : ℕ) q s :
      ((S.filtration (p s q)).levels (U j) ((z s).image (p s q))).Nonempty :=
    ⟨_,(S.filtration (p s q)).mem_levels _ ((z s).image_cycle h (nref s q)).1⟩
  have boundedLevels j (hj : j ≤ J) q s :
      BddBelow ((S.filtration (p s q)).levels (U j) ((z s).image (p s q))) :=
    ⟨_,fun _ hu => (z s).lower h (nref s q) hV (hret _ hj) hu⟩
  have fm j (hj : j ≤ J) q : Monotone (f j q) := by
    apply monotone_of_local (times_subset good) (fun _ _ => between hG) _ h.pos
    intro a b hab hd
    have near : h.Near (t b,0) (t a,0) := by
      change |(b:ℝ)-a| < _
      rwa [abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ (b:ℝ) from hab))]
    have ns : h.Near (p b q) (p a q) := near
    have hdown := S.gain (h.down (p b q) (p a q) ns rfl hab)
    have comp := (z b).downward h (z a) near rfl hab (a := p b q) (b := p a q) rfl rfl hV
    have hv := hdown.value_le (le_of_eq (add_zero (U j)))
      ((S.filtration (p a q)).bounds_mono (low j) _ comp)
      (nonemptyLevels j q b) (boundedLevels j hj q a)
    simpa only [f,add_zero] using hv
  have eqn j (hj : j ≤ J) q (s : G) : l j q s = f j q s :=
    extend_eq (fun a => (fb j hj q a).1) (fun a => (fb j hj q a).2) (fm j hj q) s
  have hwc : -(W+C) ≤ W+C := by linarith
  have entry j (hj : j ≤ J) q s :
      (z s).image (p s q) ∈ (S.filtration (p s q)).cycles (U j) (k+1) := by
    have hh := (z s).image_cycle h (nref s q)
    exact ⟨carried_mono ((S.filtration (p s q)).sublevel_mono
      (show W+C ≤ U j by linarith [low j])) _ hh.1,hh.2⟩
  refine ⟨⟨l,fun j hj q => extend_mono hwc (fun s => (fb j hj q s).2),
    fun j hj q => extend_bounds hwc (fun s => (fb j hj q s).2),?_,?_,?_⟩⟩
  · intro j hj q u
    apply extend_order hwc (fun s => (fb j hj.le q s).2)
    intro s
    exact (S.filtration (p s q)).value_anti (monotop (Nat.le_succ j)) (nonemptyLevels j q s)
      (boundedLevels (j+1) hj q s)
  · intro j hj a ha q ε hε
    let s : G := ⟨a,⟨a,ha,rfl⟩⟩
    change ¬ExactPair ((S.filtration (p s q)).sublevel (l j q s+ε))
      ((S.filtration (p s q)).sublevel (l j q s-ε)) (k+1)
    rw [eqn j hj.le q s]
    apply (S.filtration (p s q)).band (entry j hj.le q s).2 (nonemptyLevels j q s)
      (boundedLevels j hj.le q s)
    · change f j q s - ε < f j q s
      linarith [hε.1]
    · change f j q s < f j q s + ε
      linarith [hε.1]
    · linarith [(fb j hj.le q s).2,low j,hε.2]
  · intro j hj a ha q r
    let s : G := ⟨a,⟨a,ha,rfl⟩⟩
    change ∃ x, S.Crosses (p s q) (p s r) (l j q s) (l (j+1) r s) x
    rw [eqn j hj.le q s,eqn (j+1) hj r s]
    apply S.entire (h.leg _ _ (npair s q r)) (step j).ge (entry j hj.le q s) _
      (boundedLevels (j+1) hj r s)
    exact (S.filtration (p s r)).bounds_mono (low (j+1)) _
      (h.compose (nref s q) (npair s q r) (nref s r) (z s).cycle)

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings.CappedSystem

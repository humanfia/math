import Submission.Obl.Piccirillo__traceOfKirbyReductions.SheetClocks
import Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants.Approximation

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric Filter LeanEval.KnotTheory
open Submission.Lib.KirbyPants Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep (RegularParameter)
open Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants (straightSheet)
open scoped Topology NNReal unitInterval ContDiff

noncomputable section

theorem disjoint_cons {α : Type*} {n : ℕ} {D : Set α} {S : Fin n → Set α}
    (h : ∀ i, Disjoint D (S i)) (p : Pairwise fun i j => Disjoint (S i) (S j)) :
    Pairwise fun i j : Fin (n+1) => Disjoint (Fin.cons (α := fun _ => Set α) D S i) (Fin.cons (α := fun _ => Set α) D S j) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Fin.cases (fun ne => (ne rfl).elim) (fun j _ => h j)
  · exact Fin.cases (fun _ => (h i).symm) (fun j ne => p (fun e => ne (congrArg Fin.succ e)))

/-- A finite family of one-sided C¹ curves can move alongside a stationary
dotted curve. The same kernel is used on the dot and on all moving curves. -/
theorem rounded_cuff_movie {n : ℕ} {red : ℝ → R3} (rr : RegularParameter red)
    (F : Fin n → ℝ × ℝ → R3)
    (cont : ∀ i, Continuous (fun p : I × ℝ => F i (p.1,p.2)))
    (per : ∀ (t : I) i, Periodic (fun s => F i (t,s)) period)
    (inj : ∀ (t : I) i, InjOn (fun s => F i (t,s)) (Ico 0 period))
    (sided : ∀ i, SmoothSides (F i)) (lower : ∀ (t : I) i, LowerChords (fun s => F i (t,s)))
    (red_free : ∀ (t : I) i, Disjoint (range red) (range (fun s => F i (t,s))))
    (apart : ∀ t : I, Pairwise fun i j => Disjoint (range (fun s => F i (t,s))) (range (fun s => F j (t,s)))) :
    EquivalentRounds univ (Fin.cons red (fun i s => F i (0,s))) (Fin.cons red (fun i s => F i (1,s))) ∧
    ∀ (t : I) i, RegularParameter (fun s => F i (t,s)) := by
  let q (t : I) : Fin (n+1) → ℝ → R3 := Fin.cons red (fun i s => F i (t,s))
  have hl : LocallyProjected (fun _ : I => red) := by
    intro t s
    obtain ⟨L,r,m,C,hr,hm,hC,B⟩ := rr.bounds s
    exact ⟨univ,univ_mem,r,hr,m,hm,L,fun _ _ x hx y hy le => (B x hx y hy le).1⟩
  have dis (t : I) : Pairwise fun i j => Disjoint (range (q t i)) (range (q t j)) := by
    have im (i) : range (q t i) = Fin.cons (α := fun _ => Set R3) (range red) (fun i => range (fun s => F i (t,s))) i :=
      Fin.cases rfl (fun _ => rfl) i
    intro i j ne; simpa only [im] using disjoint_cons (red_free t) (apart t) ne
  obtain ⟨r,hr,move⟩ := move_mollified q (Fin.cases (rr.cont.comp continuous_snd) cont)
    (fun t => Fin.cases rr.per (per t)) (fun t => Fin.cases rr.inj (inj t))
    (Fin.cases hl fun i => (sided i).projected fun t => lower t i) dis
    isOpen_univ (fun _ _ => subset_univ _)
  exact ⟨⟨r,hr,fun φ le => CarriesIn.of_compact_move (move φ le 0 1)⟩,fun t i =>
    (sided i).regular t (lower t i) ((cont i).comp (continuous_const.prodMk continuous_id)) (per t i) (inj t i)⟩

/-- Transfer a labelled polygon on the PL sheet to a smooth replacement
through a straight interpolation having uniform positive lower chord bounds. -/
theorem sheet_replacement_rounds {D X Y Z : Set R3} (E : EmbeddedPants D X Y Z)
    {K : Set RealPlane} (sub : K ⊆ realPants) {L : ℝ≥0} (lip : LipschitzOnWith L E.f K)
    {n : ℕ} (U : Fin n → Set RealPlane) (inc : ∀ i, U i ⊆ K)
    (p : PolygonClocks (Fin.cons D (fun i => E.f '' U i))) (g : RealPlane → R3)
    (sg : ContDiff ℝ ∞ g) {m : ℝ} (hm : 0 < m)
    (bound : ∀ t : I, ∀ x ∈ K, ∀ y ∈ K, m * dist x y ≤ dist (straightSheet E.f g t x) (straightSheet E.f g t y))
    (clear : ∀ t : I, Disjoint (straightSheet E.f g t '' K) D) :
    ∃ k : (i : Fin n) → PlanarClock (U i),
      EquivalentRounds univ p.curve (Fin.cons (p.curve 0) (fun i => g ∘ (k i).curve)) := by
  choose k val using fun i => lift_sheet_clock E ((inc i).trans sub) (lip.mono (inc i))
    (p.regular i.succ) (p.straight i.succ) (p.image i.succ)
  let F (i : Fin n) (z : ℝ × ℝ) := p.curve i.succ z.2 + z.1 • (g ((k i).curve z.2)-p.curve i.succ z.2)
  have Fval (i) (t : I) (s) : F i (t,s) = straightSheet E.f g t ((k i).curve s) := by
    dsimp only [F,straightSheet]; rw [← val i]; rfl
  have into (i : Fin n) (s) : (k i).curve s ∈ K := inc i ((k i).image.le (mem_range_self s))
  have mono (t : I) : InjOn (straightSheet E.f g t) K := by
    intro x hx y hy he
    have h := bound t x hx y hy
    rw [he,dist_self] at h
    exact dist_le_zero.mp (by by_contra! pos; exact (mul_pos hm pos).not_ge h)
  have inS (i : Fin n) (t : I) : range (fun s => F i (t,s)) ⊆ straightSheet E.f g t '' K := by
    rintro _ ⟨s,rfl⟩; exact ⟨_,into i s,(Fval i t s).symm⟩
  have apart (t : I) : Pairwise fun i j => Disjoint (range (fun s => F i (t,s))) (range (fun s => F j (t,s))) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    dsimp only at he
    rw [Fval,Fval] at he
    have same := mono t (into j y) (into i x) he
    have old : Disjoint (range (p.curve i.succ)) (range (p.curve j.succ)) := by
      rw [p.image,p.image]
      exact p.apart (show i.succ ≠ j.succ from fun e => ne (Fin.succ_injective _ e))
    apply disjoint_left.mp old (mem_range_self x)
    exact ⟨y,(congrFun (val j) y).symm.trans ((congrArg E.f same).trans (congrFun (val i) x))⟩
  have smoothSides (i : Fin n) : SmoothSides (F i) := (p.straight i.succ).smoothSides.lerp
    ((k i).straight.smoothSides.comp (sg.of_le (by simp)))
  have co (t : I) (i : Fin n) : LowerChords (fun s => F i (t,s)) :=
    (k i).lower.of_domination fun s => ⟨1,zero_lt_one,m⁻¹,inv_nonneg.mpr hm.le,fun x _ y _ => by
      rw [Fval,Fval,inv_mul_eq_div,le_div_iff₀ hm,mul_comm]
      exact bound t _ (into i x) _ (into i y)⟩
  have mov := (rounded_cuff_movie (p.regular 0) F (fun i => by
    have a := (p.regular i.succ).cont.comp (continuous_snd : Continuous (Prod.snd : I × ℝ → ℝ))
    have b := (sg.continuous.comp (k i).cont).comp (continuous_snd : Continuous (Prod.snd : I × ℝ → ℝ))
    exact a.add ((continuous_subtype_val.comp continuous_fst).smul (b.sub a)))
    (fun t i => by simp_rw [Fval]; exact (k i).per.comp (straightSheet E.f g t))
    (fun t i => by simp_rw [Fval]; exact (mono t).comp (k i).inj fun x _ => into i x)
    smoothSides co (fun t i => by rw [p.image]; exact ((clear t).mono_left (inS i t)).symm) apart).1
  have start : Fin.cons (p.curve 0) (fun i s => F i (0,s)) = p.curve := by
    funext i; exact Fin.cases rfl (fun j => funext fun s => by simp [F,Fin.cons_succ]) i
  have last (i : Fin n) : (fun s => F i (1,s)) = g ∘ (k i).curve := by funext s; simp [F]
  have finish : (fun i s => F i (1,s)) = (fun i => g ∘ (k i).curve) := funext last
  exact ⟨k,by simpa only [start,finish] using mov⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions

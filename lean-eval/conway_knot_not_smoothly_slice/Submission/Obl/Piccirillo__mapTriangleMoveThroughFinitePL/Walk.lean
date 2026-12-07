import Submission.Lib.PolygonalMoves
import Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

open LeanEval.KnotTheory Set AffineMap
noncomputable section

/-- Follow the vertices, taking one time unit per edge. The last endpoint is
given separately, so concatenation is list append. -/
def walk : List R3 → R3 → ℝ → R3
  | [], b, _ => b
  | a :: v, b, t =>
    if t < 1 then lineMap a (v.headD b) t else walk v b (t - 1)

theorem walk_zero (v : List R3) (b : R3) : walk v b 0 = v.headD b := by
  cases v <;> simp [walk]

theorem walk_end (v : List R3) (b : R3) : walk v b v.length = b := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [walk, ih]

theorem walk_single {a b : R3} {t : ℝ} (ht : t ≤ 1) :
    walk [a] b t = lineMap a b t := by
  rcases ht.lt_or_eq with h | rfl <;> simp_all [walk]

theorem walk_append (v w : List R3) (b : R3) {t : ℝ} (ht : 0 ≤ t) :
    walk (v ++ w) b t = if t < v.length then walk v (w.headD b) t
      else walk w b (t - v.length) := by
  induction v generalizing t with
  | nil => simp [ht.not_gt]
  | cons a v ih =>
    rw [List.cons_append, walk, walk, List.length_cons, Nat.cast_add_one]
    by_cases h : t < 1
    · have h' : t < v.length + 1 := by linarith [Nat.cast_nonneg (α := ℝ) v.length]
      simp only [h, h', ite_true]
      cases v <;> rfl
    · simp only [h, ite_false]
      rw [ih (by linarith)]
      have h' : t - 1 < v.length ↔ t < v.length + 1 := by constructor <;> intro <;> linarith
      simp only [h']
      split <;> congr 1; ring

theorem walk_append_left (v w : List R3) (b : R3) {t : ℝ}
    (ht : t ∈ Icc 0 (v.length : ℝ)) :
    walk (v ++ w) b t = walk v (w.headD b) t := by
  rw [walk_append _ _ _ ht.1]
  rcases ht.2.lt_or_eq with h | rfl
  · simp [h]
  · simp [walk_zero, walk_end]

theorem walk_append_right (v w : List R3) (b : R3) {t : ℝ} (ht : 0 ≤ t) :
    walk (v ++ w) b (v.length + t) = walk w b t := by
  rw [walk_append _ _ _ (by positivity)]
  simp [ht.not_gt]

def trace (v : List R3) (b : R3) : Set R3 := walk v b '' Icc 0 (v.length : ℝ)

def Embedded (v : List R3) (b : R3) : Prop := InjOn (walk v b) (Icc 0 (v.length : ℝ))

theorem trace_single (a b : R3) : trace [a] b = segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  unfold trace
  simp only [List.length_singleton, Nat.cast_one]
  exact image_congr fun t ht => walk_single ht.2

theorem embedded_single {a b : R3} (h : a ≠ b) : Embedded [a] b := by
  intro s hs t ht he
  apply lineMap_injective (k := ℝ) h
  simpa only [walk_single (show s ≤ 1 by simpa using hs.2),
    walk_single (show t ≤ 1 by simpa using ht.2)] using he

private theorem append_times {m n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 ((m:ℝ) + n)) :
    t ∈ Icc 0 (m:ℝ) ∨ ∃ u ∈ Icc 0 (n:ℝ), t = m + u := by
  rcases le_total t (m:ℝ) with h | h
  · exact Or.inl ⟨ht.1, h⟩
  · exact Or.inr ⟨t-m, ⟨by linarith, by linarith [ht.2]⟩, by ring⟩

theorem trace_append (v w : List R3) (b : R3) :
    trace (v ++ w) b = trace v (w.headD b) ∪ trace w b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.length_append, Nat.cast_add] at ht
    rcases append_times ht with h | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨_, h, walk_append_left v w b h |>.symm⟩
    · exact Or.inr ⟨_, hu, walk_append_right v w b hu.1 |>.symm⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t, ⟨ht.1, ?_⟩, walk_append_left v w b ht⟩
      rw [List.length_append, Nat.cast_add]
      linarith [ht.2, Nat.cast_nonneg (α := ℝ) w.length]
    · refine ⟨v.length+t, ⟨by positivity [ht.1], ?_⟩, walk_append_right v w b ht.1⟩
      simpa using ht.2

theorem head_mem_trace (v : List R3) (b : R3) : v.headD b ∈ trace v b :=
  ⟨0, ⟨le_rfl, by positivity⟩, walk_zero ..⟩

theorem end_mem_trace (v : List R3) (b : R3) : b ∈ trace v b :=
  ⟨v.length, ⟨by positivity, le_rfl⟩, walk_end ..⟩

theorem embedded_append (v w : List R3) (b : R3) :
    Embedded (v ++ w) b ↔ Embedded v (w.headD b) ∧ Embedded w b ∧
      ∀ x ∈ trace v (w.headD b), x ∈ trace w b → x = w.headD b := by
  have leftmem {t : ℝ} (ht : t ∈ Icc 0 (v.length:ℝ)) :
      t ∈ Icc 0 ((v++w).length:ℝ) := by
    rw [List.length_append, Nat.cast_add]
    exact ⟨ht.1, ht.2.trans (le_add_of_nonneg_right (by positivity))⟩
  have rightmem {t : ℝ} (ht : t ∈ Icc 0 (w.length:ℝ)) :
      v.length + t ∈ Icc 0 ((v++w).length:ℝ) := by
    rw [List.length_append, Nat.cast_add]
    exact ⟨add_nonneg (by positivity) ht.1, by simpa using ht.2⟩
  constructor
  · intro hi
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht h
      exact hi (leftmem hs) (leftmem ht) (by rwa [walk_append_left _ _ _ hs, walk_append_left _ _ _ ht])
    · intro s hs t ht h
      have := hi (rightmem hs) (rightmem ht) (by
        rwa [walk_append_right _ _ _ hs.1, walk_append_right _ _ _ ht.1])
      linarith
    · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
      have he := hi (leftmem hs) (rightmem ht) (by
        simpa only [walk_append_left v w b hs, walk_append_right v w b ht.1] using h.symm)
      rw [show s = v.length by linarith [hs.2, ht.1], walk_end]
  · rintro ⟨hl, hr, hx⟩ s hs t ht h
    have cross {s t : ℝ} (hs : s ∈ Icc 0 (v.length:ℝ)) (ht : t ∈ Icc 0 (w.length:ℝ))
        (he : walk v (w.headD b) s = walk w b t) : s = v.length + t := by
      have hpoint := hx _ ⟨s, hs, rfl⟩ ⟨t, ht, he.symm⟩
      have hs' := hl hs (show (v.length:ℝ) ∈ Icc 0 _ from ⟨by positivity, le_rfl⟩)
        (hpoint.trans (walk_end ..).symm)
      have ht' := hr ht (show (0:ℝ) ∈ Icc 0 (w.length:ℝ) from ⟨le_rfl, by positivity⟩)
        (he.symm.trans (hpoint.trans (walk_zero ..).symm))
      rw [hs', ht', add_zero]
    rw [List.length_append, Nat.cast_add] at hs ht
    rcases append_times hs with hs' | ⟨u, hu, rfl⟩ <;>
      rcases append_times ht with ht' | ⟨r, hr', rfl⟩
    · exact hl hs' ht' (by simpa only [walk_append_left v w b hs', walk_append_left v w b ht'] using h)
    · exact cross hs' hr' (by simpa only [walk_append_left v w b hs', walk_append_right v w b hr'.1] using h)
    · exact (cross ht' hu (by
        simpa only [walk_append_right v w b hu.1, walk_append_left v w b ht'] using h.symm)).symm
    · exact congrArg ((v.length:ℝ) + ·) (hr hu hr' (by
        simpa only [walk_append_right v w b hu.1, walk_append_right v w b hr'.1] using h))

private theorem walk_edge (v : List R3) (b : R3) (k : ℕ) (hk : k < v.length)
    {u : ℝ} (hu : u ∈ Ico 0 1) :
    walk v b (k + u) = lineMap v[k] (v.getD (k+1) b) u := by
  induction v generalizing k with
  | nil => simp at hk
  | cons a v ih =>
    cases k with
    | zero => cases v <;> simp [walk, hu.2]
    | succ k =>
      have h : ¬ ((k:ℝ) + 1 + u < 1) := by linarith [Nat.cast_nonneg (α := ℝ) k, hu.1]
      simpa [walk, h, show (k:ℝ) + 1 + u - 1 = k + u by ring] using ih k (by simpa using hk)

theorem walk_eq_plCurve (P : PLKnot) :
    EqOn (walk P.vertices (P.vertices.headD 0)) (plCurve P.vertices)
      (Ico 0 (P.vertices.length : ℝ)) := by
  intro t ht
  let k := ⌊t⌋₊
  have hk : k < P.vertices.length := (Nat.floor_lt ht.1).2 ht.2
  have hlow : (k:ℝ) ≤ t := Nat.floor_le ht.1
  have hup : t < (k:ℝ) + 1 := Nat.lt_floor_add_one t
  have hw := walk_edge P.vertices (P.vertices.headD 0) k hk
    (u := t-k) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel] at hw
  have hv (j : ℕ) : Submission.Lib.PolygonMotion.vertex P j =
      P.vertices.getD (j % P.vertices.length) 0 := by
    simp only [Submission.Lib.PolygonMotion.vertex, ← Int.natCast_mod, Int.toNat_natCast]
  have h₀ := hv k
  rw [Nat.mod_eq_of_lt hk, List.getD_eq_getElem _ _ hk] at h₀
  have h₁ : Submission.Lib.PolygonMotion.vertex P (k + 1) =
      P.vertices.getD (k+1) (P.vertices.headD 0) := by
    rw [← Nat.cast_add_one, hv]
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with hj | hj
    · simp only [Nat.mod_eq_of_lt hj, List.getD_eq_getElem _ _ hj]
    · change k + 1 = P.vertices.length at hj
      rw [hj, Nat.mod_self, ← List.headD_eq_getD]
      simp
  rw [hw, Submission.Lib.PolygonMotion.pl_edge P (k:ℤ) t (by
    push_cast
    exact ⟨hlow, hup.le⟩), Submission.Lib.PolygonMotion.edgeVelocity, h₀, h₁]
  simp only [lineMap_apply, vsub_eq_sub, vadd_eq_add, Int.cast_natCast, add_comm]

theorem image_eq_trace (P : PLKnot) : P.image = trace P.vertices (P.vertices.headD 0) := by
  calc
    _ = walk P.vertices (P.vertices.headD 0) '' Ico 0 (P.vertices.length:ℝ) :=
      image_congr (walk_eq_plCurve P).symm
    _ = _ := by
      apply Subset.antisymm (image_mono Ico_subset_Icc_self)
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h | rfl
      · exact ⟨_, ⟨ht.1, h⟩, rfl⟩
      · refine ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
        · exact_mod_cast (show 0 < P.vertices.length by have := P.three_le; omega)
        · rw [walk_end, walk_zero]
          cases P.vertices <;> rfl

theorem simple_iff_walk (P : PLKnot) : P.IsSimple ↔
    InjOn (walk P.vertices (P.vertices.headD 0)) (Ico 0 (P.vertices.length:ℝ)) := by
  constructor
  · intro hi
    exact (show InjOn (plCurve P.vertices) _ from fun s hs t ht => hi s t hs ht).congr
      (walk_eq_plCurve P).symm
  · intro hi s t hs ht
    exact (hi.congr (walk_eq_plCurve P)) hs ht

theorem simple_join {v w : List R3} {a b : R3} (hb : w.headD a = b)
    (hl : Embedded v b) (hr : Embedded w a)
    (hinter : ∀ x ∈ trace v b, x ∈ trace w a → x = a ∨ x = b) :
    InjOn (walk (v ++ w) a) (Ico 0 ((v++w).length:ℝ)) := by
  have part {t : ℝ} (ht : t ∈ Ico 0 ((v++w).length:ℝ)) :
      t ∈ Ico 0 (v.length:ℝ) ∨ ∃ u ∈ Ico 0 (w.length:ℝ), t = v.length + u := by
    by_cases h : t < v.length
    · exact Or.inl ⟨ht.1, h⟩
    · refine Or.inr ⟨t-v.length, ⟨by linarith, ?_⟩, by ring⟩
      have h' := ht.2
      rw [List.length_append, Nat.cast_add] at h'
      linarith
  have leftEq {s : ℝ} (hs : s ∈ Ico 0 (v.length:ℝ)) :
      walk (v++w) a s = walk v b s := hb ▸ walk_append_left v w a (Ico_subset_Icc_self hs)
  have cross {s t : ℝ} (hs : s ∈ Ico 0 (v.length:ℝ)) (ht : t ∈ Ico 0 (w.length:ℝ))
      (he : walk v b s = walk w a t) : False := by
    rcases hinter _ ⟨s,Ico_subset_Icc_self hs,rfl⟩ ⟨t,Ico_subset_Icc_self ht,he.symm⟩ with h | h
    · have := hr (Ico_subset_Icc_self ht) ⟨Nat.cast_nonneg _,le_rfl⟩
        (he.symm.trans (h.trans (walk_end ..).symm))
      exact ht.2.ne this
    · have := hl (Ico_subset_Icc_self hs) ⟨Nat.cast_nonneg _,le_rfl⟩ (h.trans (walk_end ..).symm)
      exact hs.2.ne this
  intro s hs t ht he
  rcases part hs with hs' | ⟨u, hu, rfl⟩ <;> rcases part ht with ht' | ⟨r, hr', rfl⟩
  · exact hl (Ico_subset_Icc_self hs') (Ico_subset_Icc_self ht') (by
      rwa [← leftEq hs', ← leftEq ht'])
  · exact (cross hs' hr' (by simpa only [leftEq hs', walk_append_right v w a hr'.1] using he)).elim
  · exact (cross ht' hu (by simpa only [leftEq ht', walk_append_right v w a hu.1] using he.symm)).elim
  · exact congrArg ((v.length:ℝ) + ·) (hr (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hr') (by
      simpa only [walk_append_right v w a hu.1, walk_append_right v w a hr'.1] using he))

/-- Unoriented geometric operations on simple polygonal arcs. -/
inductive PolyArc : R3 → R3 → Set R3 → Prop
  | edge {a b} (h : a ≠ b) : PolyArc a b (segment ℝ a b)
  | join {a b c S T} : PolyArc a b S → PolyArc b c T →
      (∀ x ∈ S, x ∈ T → x = b) → PolyArc a c (S ∪ T)

theorem PolyArc.symm {a b S} (h : PolyArc a b S) : PolyArc b a S := by
  induction h with
  | edge h => simpa only [segment_symm ℝ _ _] using (PolyArc.edge h.symm)
  | join _ _ h ih₁ ih₂ =>
    rw [union_comm]
    exact ih₂.join ih₁ (fun x hx hx' => h x hx' hx)

theorem PolyArc.realize {a b S} (h : PolyArc a b S) :
    ∃ l : List R3, Embedded (a::l) b ∧ trace (a::l) b = S := by
  induction h with
  | edge h => exact ⟨[], embedded_single h, trace_single ..⟩
  | @join a u b S T _ _ hi ih₁ ih₂ =>
    obtain ⟨l, hl, hS⟩ := ih₁
    obtain ⟨r, hr, hT⟩ := ih₂
    refine ⟨l ++ u::r, (embedded_append (a::l) (u::r) b).2 ⟨hl, hr, ?_⟩, ?_⟩
    · simpa only [List.headD_cons, hS, hT] using hi
    · exact (trace_append (a::l) (u::r) b).trans (by simp [hS, hT])

theorem polyArc_of_embedded (a : R3) (l : List R3) (b : R3) (h : Embedded (a::l) b) :
    PolyArc a b (trace (a::l) b) := by
  induction l generalizing a with
  | nil =>
    rw [trace_single]
    apply PolyArc.edge
    rintro rfl
    have h' := h (show (0:ℝ) ∈ Icc 0 ([a].length:ℝ) by simp)
      (show (1:ℝ) ∈ Icc 0 ([a].length:ℝ) by simp) (by simp [walk])
    norm_num at h'
  | cons c l ih =>
    obtain ⟨hl, hr, hj⟩ := (embedded_append [a] (c::l) b).1 h
    rw [show a::c::l = [a] ++ c::l by rfl, trace_append, List.headD_cons, trace_single]
    have hac : a ≠ c := by
      rintro rfl
      have := hl (show (0:ℝ) ∈ Icc 0 ([a].length:ℝ) by simp)
        (show (1:ℝ) ∈ Icc 0 ([a].length:ℝ) by simp) (by simp [walk])
      norm_num at this
    exact (PolyArc.edge hac).join (ih c hr) (by simpa [trace_single] using hj)

theorem PolyArc.map {f : R3 → R3} (hf : Function.Injective f)
    (he : ∀ a b : R3, a ≠ b → PolyArc (f a) (f b) (f '' segment ℝ a b))
    {a b S} (h : PolyArc a b S) : PolyArc (f a) (f b) (f '' S) := by
  induction h with
  | edge h => exact he _ _ h
  | join _ _ hj ih₁ ih₂ =>
    rw [image_union]
    apply ih₁.join ih₂
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    exact congrArg f (hj x hx (hf eq ▸ hy))

end
end Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

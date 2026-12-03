import Submission.Obl.RankMarkedCut.Blocks
import Submission.Obl.RankMarkedCut.Marked

namespace Submission.Obl.RankMarkedCut

variable {D X : Type*}

/-- Tag each exterior occurrence by its own dart, leaving gap letters untagged. -/
def tagLetter (l : D → X) (a : D) : X × Option D := (l a, some a)

def tagGap (g : D → List X) (a : D) : List (X × Option D) :=
  (g a).map (fun x => (x, none))

@[simp] theorem map_blocks_tag (l : D → X) (g : D → List X) (L : List D) :
    (blocks (tagLetter l) (tagGap g) L).map Prod.fst = blocks l g L := by
  simp [blocks, tagLetter, tagGap, List.map_flatMap, List.map_map, Function.comp_def]

@[simp] theorem map_core_tag (l : D → X) (g : D → List X) (L : List D) :
    (core (tagLetter l) (tagGap g) L).map Prod.fst = core l g L := by
  rw [map_core]
  simp [tagLetter, tagGap, List.map_map, Function.comp_def]

/-- A marked letter of an annotated block spelling carries its own dart. -/
theorem marked_mem_tagged_blocks (E : X → Bool) (l : D → X) (g : D → List X)
    (hg : ∀ a, ∀ x ∈ g a, E x = false) (L : List D) {z : X × Option D}
    (hz : z ∈ blocks (tagLetter l) (tagGap g) L) (he : E z.1 = true) :
    ∃ a ∈ L, z = (l a, some a) := by
  obtain ⟨a, ha, hza⟩ := List.mem_flatMap.mp hz
  rcases List.mem_append.mp hza with hzL | hzG
  · exact ⟨a, ha, by simpa [tagLetter] using hzL⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hzG
    rw [hg a x hx] at he
    contradiction

/-- A marked letter of an annotated core carries a dart in its port interval. -/
theorem marked_mem_tagged_core (E : X → Bool) (l : D → X) (g : D → List X)
    (hg : ∀ a, ∀ x ∈ g a, E x = false) (L : List D) {z : X × Option D}
    (hz : z ∈ core (tagLetter l) (tagGap g) L) (he : E z.1 = true) :
    ∃ a ∈ L, z = (l a, some a) :=
  marked_mem_tagged_blocks E l g hg L
    ((core_prefix (tagLetter l) (tagGap g) L).subset hz) he

/-- Lift a cyclic spelling cut through a letter map, with its exact prefix
and suffix spellings. -/
theorem lift_rotation_split {Y : Type*} (f : X → Y) (B : List X) (P T : List Y)
    (h : B.map f ~r P ++ T) :
    ∃ Pt Tt, Pt.map f = P ∧ Tt.map f = T ∧ B ~r Pt ++ Tt := by
  obtain ⟨j, hj⟩ := h
  let W := B.rotate j
  refine ⟨W.take P.length, W.drop P.length, ?_, ?_, ?_⟩
  · simp only [W, List.map_take, List.map_rotate, hj, List.take_left]
  · simp only [W, List.map_drop, List.map_rotate, hj, List.drop_left]
  · rw [List.take_append_drop]
    exact ⟨j, rfl⟩

/-- Core endpoints inherit the exterior marking of their port labels. -/
theorem core_marked_head (E : X → Bool) (l : D → X) (g : D → List X)
    (hl : ∀ a, E (l a) = true) (L : List D) {x : X}
    (hx : (core l g L).head? = some x) : E x = true := by
  rw [head_core] at hx
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact hl a

theorem core_marked_last (E : X → Bool) (l : D → X) (g : D → List X)
    (hl : ∀ a, E (l a) = true) (L : List D) {x : X}
    (hx : (core l g L).getLast? = some x) : E x = true := by
  rw [last_core] at hx
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact hl a

/-- The property of being a cyclic infix is independent of the chosen rotation. -/
theorem cyclic_infix_rotated {U W W' : List X} (h : W ~r W')
    (hu : ∃ j, U <:+: W.rotate j) : ∃ j, U <:+: W'.rotate j := by
  obtain ⟨j, hj⟩ := hu
  obtain ⟨k, hk⟩ := h.symm.trans ⟨j, rfl⟩
  exact ⟨k, by rw [hk]; exact hj⟩

/-- Two disjoint port intervals select a literal core in `P`, preserving all
coefficient spellings despite the arbitrary cyclic cut of the outer boundary. -/
theorem two_orbit_cores_infix (E : X → Bool) (l : D → X) (g : D → List X)
    (hl : ∀ a, E (l a) = true) (hg : ∀ a, ∀ x ∈ g a, E x = false)
    (L : List D) (ρ : Equiv.Perm D) (hs : L.rotate 1 = L.map ρ)
    (P T : List X) (hW : blocks l g L ~r P ++ T)
    (ht : (T.filter E).length ≤ 1)
    {a b : D} (ha : a ∈ L) (hb : b ∈ L)
    {k m : ℕ} (hk : k ≤ L.length) (hm : m ≤ L.length)
    (hk₂ : 2 ≤ k) (hm₂ : 2 ≤ m)
    (hd : ∀ i j, i < k → j < m → (ρ ^ i) a ≠ (ρ ^ j) b) :
    core l g (orbit ρ a k) <:+: P ∨ core l g (orbit ρ b m) <:+: P := by
  let lt := tagLetter l
  let gt := tagGap g
  let B := blocks lt gt L
  have hB : B.map Prod.fst ~r P ++ T := by simpa [B, lt, gt] using hW
  obtain ⟨j, hj⟩ := hB
  let W := B.rotate j
  let Pt := W.take P.length
  let Tt := W.drop P.length
  have hf : W.map Prod.fst = P ++ T := by simpa [W, List.map_rotate] using hj
  have hPt : Pt.map Prod.fst = P := by
    simp only [Pt, List.map_take, hf, List.take_left]
  have hTt : Tt.map Prod.fst = T := by
    simp only [Tt, List.map_drop, hf, List.drop_left]
  have hsplit : Pt ++ Tt = W := List.take_append_drop _ _
  let Et : X × Option D → Bool := fun x => E x.1
  have ht' : (Tt.filter Et).length ≤ 1 := by
    have hh := congrArg (fun U : List X => (U.filter E).length) hTt
    simpa [List.filter_map, Et, Function.comp_def] using hh.le.trans ht
  let U := core lt gt (orbit ρ a k)
  let V := core lt gt (orbit ρ b m)
  have hcyc : B ~r Pt ++ Tt := by rw [hsplit]; exact ⟨j, rfl⟩
  have hu : ∃ j, U <:+: (Pt ++ Tt).rotate j :=
    cyclic_infix_rotated hcyc (core_orbit_cyclic lt gt L ρ hs ha hk)
  have hv : ∃ j, V <:+: (Pt ++ Tt).rotate j :=
    cyclic_infix_rotated hcyc (core_orbit_cyclic lt gt L ρ hs hb hm)
  have hmarked : ∀ a, Et (lt a) = true := hl
  have hdis : ∀ z, Et z = true → z ∈ U → z ∈ V → False := by
    intro z he hzU hzV
    obtain ⟨i, hi, hzi⟩ := marked_mem_tagged_core E l g hg _ hzU he
    obtain ⟨i', hi', hzi'⟩ := marked_mem_tagged_core E l g hg _ hzV he
    have hii : i = i' := Option.some.inj (congrArg Prod.snd (hzi.symm.trans hzi'))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi'
    exact hd u v (List.mem_range.mp hu) (List.mem_range.mp hv) hii
  have hU₂ : 2 ≤ U.length := hk₂.trans (by simpa [U] using length_core lt gt (orbit ρ a k))
  have hV₂ : 2 ≤ V.length := hm₂.trans (by simpa [V] using length_core lt gt (orbit ρ b m))
  rcases two_cyclic_intervals Et ht' hU₂ hV₂
      (fun x hx => core_marked_head Et lt gt hmarked _ hx)
      (fun x hx => core_marked_last Et lt gt hmarked _ hx)
      (fun x hx => core_marked_head Et lt gt hmarked _ hx)
      (fun x hx => core_marked_last Et lt gt hmarked _ hx) hu hv hdis with hU | hV
  · left
    simpa [U, lt, gt, hPt] using hU.map Prod.fst
  · right
    simpa [V, lt, gt, hPt] using hV.map Prod.fst

end Submission.Obl.RankMarkedCut

-- Adapted from: here:o008
import Submission.Lib.WideBandCells

/-!
# Fixed-anchor comparisons between affine forms

Each test joins a source of slope one or two to its reflection in a fixed
anchor of the indicated colour. The tests force implications for any word
which passes them. Translating the divided input keeps the anchors fixed.
-/

open Filter Set
open scoped Pointwise
open Submission.Lib.WideBandCells

namespace Submission.Lib.WideBandAnchorPaths
noncomputable section

variable {e : Bool → ℕ → ℕ} {D : Cells} {domains : Site → Set (ZMod D.modulus)}

/-- An increasing-rank edge with its numerical anchor and its two residue tests. -/
structure AnchorTest (e : Bool → ℕ → ℕ) (D : Cells) (domains : Site → Set (ZMod D.modulus)) where
  src : Site
  dst : Site
  c : Bool
  slope : ℤ
  x : ℤ
  y : ℤ
  edge : Edge D.opposed src dst c
  level : (slope = 1 ∧ src = .base) ∨ (slope = 2 ∧ dst = .base)
  src_mem : (x : ZMod D.modulus) ∈ domains src
  dst_mem : (y : ZMod D.modulus) ∈ domains dst
  pos : 0 < 2*x-y
  anchor_col : colour e (2*x-y) = c

theorem AnchorTest.levels (t : AnchorTest e D domains) :
    D.AtLevel t.slope t.src ∧ D.AtLevel (2*t.slope) t.dst := by
  obtain ⟨u,v,c,s,x,y,edge,level,hx,hy,hp,hc⟩ := t
  have hn (d : Bool) : middle D.opposed d ≠ .base := by
    cases D.opposed <;> cases d <;> simp [middle]
  cases edge with
  | out c =>
    obtain ⟨rfl, _⟩ := level.resolve_right (fun h ↦ hn c h.2)
    exact ⟨Or.inl ⟨rfl,rfl⟩, Or.inr (Or.inl ⟨rfl,c,rfl⟩)⟩
  | back hop c =>
    obtain ⟨rfl, _⟩ := level.resolve_left (fun h ↦ hn c h.2)
    exact ⟨Or.inr (Or.inl ⟨rfl,c,rfl⟩), Or.inr (Or.inr ⟨rfl,hop,rfl⟩)⟩

def AnchorTest.Passes (t : AnchorTest e D domains) (W : ℤ → ℤ → Bool) : Prop :=
  ¬ (W t.slope t.x = t.c ∧ W (2*t.slope) t.y = t.c)

private def AnchorTest.shift (t : AnchorTest e D domains) (k : ℤ) : AnchorTest e D domains where
  src := t.src
  dst := t.dst
  c := t.c
  slope := t.slope
  x := t.x+t.slope*D.modulus*k
  y := t.y+(2*t.slope)*D.modulus*k
  edge := t.edge
  level := t.level
  src_mem := by simpa using t.src_mem
  dst_mem := by simpa using t.dst_mem
  pos := by linear_combination t.pos
  anchor_col := by
    convert t.anchor_col using 2
    ring

/-- At most `k` fixed tests force the first colour occurrence to imply the second. -/
def Forces (e : Bool → ℕ → ℕ) (D : Cells) (domains : Site → Set (ZMod D.modulus)) (k : ℕ)
    (s v : ℤ) (c : Bool) (s' v' : ℤ) (c' : Bool) : Prop :=
  ∃ ts : List (AnchorTest e D domains), ts.length ≤ k ∧
    ∀ W : ℤ → ℤ → Bool, (∀ t ∈ ts, t.Passes W) → W s v = c → W s' v' = c'

private theorem forces_refl (s v : ℤ) (c : Bool) : Forces e D domains 0 s v c s v c :=
  ⟨[], le_rfl, fun _ _ h ↦ h⟩

private theorem Forces.trans {k l s v c s' v' c' s'' v'' c''}
    (h : Forces e D domains k s v c s' v' c') (g : Forces e D domains l s' v' c' s'' v'' c'') :
    Forces e D domains (k+l) s v c s'' v'' c'' := by
  obtain ⟨u,hu,fu⟩ := h
  obtain ⟨v,hv,fv⟩ := g
  refine ⟨u++v, by simpa using Nat.add_le_add hu hv, fun W hp hw ↦ ?_⟩
  exact fv W (fun t ht ↦ hp t (List.mem_append_right _ ht))
    (fu W (fun t ht ↦ hp t (List.mem_append_left _ ht)) hw)

private theorem Forces.translate {k s v c s' v' c'} (h : Forces e D domains k s v c s' v' c')
    (j : ℤ) : Forces e D domains k s (v+s*D.modulus*j) c s' (v'+s'*D.modulus*j) c' := by
  obtain ⟨ts,hlen,hw⟩ := h
  refine ⟨ts.map (·.shift j), by simpa using hlen, fun W ht hv ↦ ?_⟩
  exact hw (fun q u ↦ W q (u+q*D.modulus*j))
    (fun t hmem ↦ ht (t.shift j) (List.mem_map.mpr ⟨t,hmem,rfl⟩)) hv

private theorem forward_test (t : AnchorTest e D domains) :
    Forces e D domains 1 t.slope t.x t.c (2*t.slope) t.y (!t.c) := by
  refine ⟨[t], le_rfl, fun W ht h ↦ ?_⟩
  have hn : W (2*t.slope) t.y ≠ t.c := fun he ↦ ht t (by simp) ⟨h,he⟩
  cases h₁ : W (2*t.slope) t.y <;> cases h₂ : t.c <;> simp_all

private theorem backward_test (t : AnchorTest e D domains) :
    Forces e D domains 1 (2*t.slope) t.y t.c t.slope t.x (!t.c) := by
  refine ⟨[t], le_rfl, fun W ht h ↦ ?_⟩
  have hn : W t.slope t.x ≠ t.c := fun he ↦ ht t (by simp) ⟨he,h⟩
  cases h₁ : W t.slope t.x <;> cases h₂ : t.c <;> simp_all

private theorem anchor_in_progression (ho : UniformAnchorOrder e) (M : ℕ) (hM : 0 < M)
    (v : ℤ) (c : Bool) : ∃ f : ℤ, 0 < f ∧ colour e f = c ∧ (f : ZMod M) = v := by
  obtain ⟨h,hh,ho⟩ := ho
  obtain ⟨n, hn⟩ := (ho M hM v c).exists
  rcases h with _ | h
  · omega
  rw [succ_nsmul] at hn
  obtain ⟨_, _, d, hd, _⟩ := hn
  exact ⟨(M:ℤ)*d+v,hd.2.1, hd.2.2, by simp⟩

private theorem test_on_edge {t u : Site} {c : Bool} {s x y : ℤ} (hedge : Edge D.opposed t u c)
    (hlevel : (s = 1 ∧ t = .base) ∨ (s = 2 ∧ u = .base)) (hx : (x : ZMod D.modulus) ∈ domains t)
    (hy : (y : ZMod D.modulus) ∈ domains u) (hp : 0 < 2*x-y) (hc : colour e (2*x-y) = c) :
    Forces e D domains 1 s x c (2*s) y (!c) ∧ Forces e D domains 1 (2*s) y c s x (!c) := by
  let test : AnchorTest e D domains := ⟨t,u,c,s,x,y,hedge,hlevel,hx,hy,hp,hc⟩
  exact ⟨forward_test test, backward_test test⟩

private theorem exists_test (ho : UniformAnchorOrder e)
    (hdom : ∀ t, (D.centre t : ZMod D.modulus) ∈ domains t)
    {t u : Site} {c : Bool} {s x : ℤ} (hedge : Edge D.opposed t u c)
    (hlevel : (s = 1 ∧ t = .base) ∨ (s = 2 ∧ u = .base)) (hx : (x : ZMod D.modulus) ∈ domains t) :
    ∃ y : ℤ, (y : ZMod D.modulus) ∈ domains u ∧
      Forces e D domains 1 s x c (2*s) y (!c) ∧
      Forces e D domains 1 (2*s) y c s x (!c) := by
  obtain ⟨f, hf, hc, hz⟩ := anchor_in_progression ho D.modulus D.positive (2*x-D.centre u) c
  have hy : ((2*x-f : ℤ) : ZMod D.modulus) ∈ domains u := by
    simpa [hz] using hdom u
  refine ⟨2*x-f, hy, test_on_edge hedge hlevel hx hy ?_ ?_⟩ <;>
    rwa [show 2*x-(2*x-f) = f by ring]

private theorem Forces.mono {k l s v c s' v' c'} (h : Forces e D domains k s v c s' v' c')
    (hle : k ≤ l) : Forces e D domains l s v c s' v' c' := by
  obtain ⟨ts, hn, hw⟩ := h
  exact ⟨ts, hn.trans hle, hw⟩

/-- For every admissible anchor index in one fixed progression, a pair of
paths with the same last site transfers the starting colour to the displaced
base site. The paths use at most four tests. -/
private theorem anchor_step (ho : UniformAnchorOrder e)
    (hdom : ∀ t, (D.centre t : ZMod D.modulus) ∈ domains t)
    {a b : ℤ} (ha : (a : ZMod D.modulus) ∈ domains .base)
    (hb : (b : ZMod D.modulus) ∈ domains .base) (c : Bool) :
    ∃ (M : ℕ) (v : ℤ) (d : Bool), 0 < M ∧ ∀ i ∈ anchors e M v d,
      Forces e D domains 4 1 a c 1 (b+D.modulus*i) c := by
  have hb' (i : ℕ) : ((b+D.modulus*(i:ℤ) : ℤ) : ZMod D.modulus) ∈ domains .base := by
    simpa using hb
  rcases hop : D.opposed with _|_
  · have he (x : Bool) : Edge D.opposed .base .upper x := by
      simpa [hop,middle] using (Edge.out (opposed := D.opposed) x)
    obtain ⟨y, hy, h₁, _⟩ := exists_test ho hdom (s := 1) (he c) (Or.inl ⟨rfl, rfl⟩) ha
    refine ⟨2*D.modulus, 2*b-y, !c, by have := D.positive; omega, ?_⟩
    intro i hi
    have hf : 2*(b+(D.modulus:ℤ)*i)-y = ((2*D.modulus : ℕ):ℤ)*i+(2*b-y) := by push_cast; ring
    obtain ⟨_,hp,hcol⟩ := hi
    have h₂ := (test_on_edge (he (!c)) (s := 1) (Or.inl ⟨rfl, rfl⟩) (hb' i) hy
      (hf.symm ▸ hp) (hf.symm ▸ hcol)).2
    exact (by simpa using (h₁.trans h₂).mono (show 1+1 ≤ 4 by decide))
  · let w := middle D.opposed c
    let u := middle D.opposed (!c)
    obtain ⟨y, hy, h₁, _⟩ := exists_test ho hdom (s := 1) (Edge.out c) (Or.inl ⟨rfl, rfl⟩) ha
    obtain ⟨z, hz, h₂, _⟩ := exists_test ho hdom (s := 2) (Edge.back hop c) (Or.inr ⟨rfl, rfl⟩) hy
    obtain ⟨y', hy', _, h₄⟩ := exists_test ho hdom (s := 1) (Edge.out (!c)) (Or.inl ⟨rfl, rfl⟩) hb
    refine ⟨4*D.modulus, 2*y'-z, c, by have := D.positive; omega, ?_⟩
    intro i hi
    have hy'i : ((y'+2*(D.modulus:ℤ)*i : ℤ) : ZMod D.modulus) ∈ domains u := by simpa using hy'
    have hf : 2*(y'+2*(D.modulus:ℤ)*i)-z = ((4*D.modulus : ℕ):ℤ)*i+(2*y'-z) := by push_cast; ring
    obtain ⟨_,hp,hcol⟩ := hi
    have h₃ := (test_on_edge (Edge.back hop (!c)) (s := 2) (Or.inr ⟨rfl, rfl⟩) hy'i hz
      (hf.symm ▸ hp) (by simpa [hf] using hcol)).2
    have tail := h₄.translate (i:ℤ)
    simp only [Bool.not_not] at h₂ h₃ tail
    norm_num only at h₁ h₂ h₃ tail
    simp only [one_mul] at tail
    exact ((h₁.trans h₂).trans h₃).trans tail

private theorem anchor_walk {B : Set ℕ} {a : ℤ} {c : Bool}
    (step : ∀ i ∈ B, Forces e D domains 4 1 a c 1 (a+D.modulus*i) c)
    (h : ℕ) : ∀ n ∈ h • B, Forces e D domains (4*h) 1 a c 1 (a+D.modulus*n) c := by
  induction h with
  | zero =>
    intro n hn
    have hn' : n = 0 := by simpa using hn
    simpa [hn'] using (forces_refl (e := e) (D := D) (domains := domains) 1 a c)
  | succ h ih =>
    intro n hn
    rw [succ_nsmul] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    have tail := (step y hy).translate (x:ℤ)
    simp only [one_mul] at tail
    have path := (ih x hx).trans tail
    convert path using 1
    push_cast
    ring

private theorem eventual_transfers
    (h : ℕ) (hh : 0 < h) (hs : ∀ (M : ℕ), 0 < M → ∀ (v : ℤ) (c : Bool),
      ∀ᶠ n : ℕ in atTop, n ∈ h • anchors e M v c)
    (hdom : ∀ t, (D.centre t : ZMod D.modulus) ∈ domains t)
    {a b : ℤ} (ha : (a : ZMod D.modulus) ∈ domains .base)
    (hb : (b : ZMod D.modulus) ∈ domains .base) (c : Bool) :
    ∀ᶠ n : ℕ in atTop, Forces e D domains (4+4*h) 1 a c 1 (b+D.modulus*n) c := by
  have ho : UniformAnchorOrder e := ⟨h, hh, hs⟩
  obtain ⟨M, v, d, hM, first⟩ := anchor_step ho hdom ha hb c
  have hne : (anchors e M v d).Nonempty := by
    obtain ⟨n, hn⟩ := (hs M hM v d).exists
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [succ_nsmul] at hn
    obtain ⟨_, _, i, hi, _⟩ := hn
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨M', v', d', hM', next⟩ := anchor_step ho hdom hb hb c
  filter_upwards [(tendsto_sub_atTop_nat i).eventually (hs M' hM' v' d'), eventually_ge_atTop i]
    with n hn hni
  have tail := (anchor_walk next h (n-i) hn).translate (i:ℤ)
  simp only [one_mul] at tail
  have path := (first i hi).trans tail
  convert path using 1
  rw [Nat.cast_sub hni]
  ring

/-- Uniformly many anchored tests force any two admissible base offsets to
carry the same colour. The bound depends only on the uniform additive order.
The domain may be a full residue type or the single centre residue at each site. -/
theorem uniform_base_comparisons (ho : UniformAnchorOrder e) :
    ∃ K : ℕ, ∀ (D : Cells) (domains : Site → Set (ZMod D.modulus)),
      (∀ t, (D.centre t : ZMod D.modulus) ∈ domains t) →
      ∀ a b : ℤ, (a : ZMod D.modulus) ∈ domains .base → (b : ZMod D.modulus) ∈ domains .base →
      ∃ ts : List (AnchorTest e D domains), ts.length ≤ K ∧
        ∀ W : ℤ → ℤ → Bool, (∀ t ∈ ts, t.Passes W) → W 1 a = W 1 b := by
  obtain ⟨h, hh, hs⟩ := ho
  refine ⟨4*(4+4*h), ?_⟩
  intro D dom hd a b ha hb
  have hf (c : Bool) : Forces e D dom (2*(4+4*h)) 1 a c 1 b c := by
    have hboth := (eventual_transfers h hh hs hd ha (hd .base) c).and
      (eventual_transfers h hh hs hd hb (hd .base) (!c))
    obtain ⟨n, ⟨u,hu,fu⟩, v,hv,fv⟩ := hboth.exists
    refine ⟨u++v, by simp only [List.length_append]; omega, fun W hpass hw ↦ ?_⟩
    have hne : W 1 b ≠ !c := by
      intro H
      have h₁ := fu W (fun t ht ↦ hpass t (List.mem_append_left _ ht)) hw
      have h₂ := fv W (fun t ht ↦ hpass t (List.mem_append_right _ ht)) H
      cases c <;> simp_all
    cases c <;> cases hvv : W 1 b <;> simp_all
  obtain ⟨u, hu, fu⟩ := hf false
  obtain ⟨v, hv, fv⟩ := hf true
  refine ⟨u++v, by simp only [List.length_append]; omega, fun W hpass ↦ ?_⟩
  cases h : W 1 a with
  | false => exact (fu W (fun t ht ↦ hpass t (List.mem_append_left _ ht)) h).symm
  | true => exact (fv W (fun t ht ↦ hpass t (List.mem_append_right _ ht)) h).symm

private theorem exists_test_to (ho : UniformAnchorOrder e)
    (hdom : ∀ t, (D.centre t : ZMod D.modulus) ∈ domains t)
    {t u : Site} {c : Bool} {s y : ℤ} (hedge : Edge D.opposed t u c)
    (hlevel : (s = 1 ∧ t = .base) ∨ (s = 2 ∧ u = .base))
    (hy : (y : ZMod D.modulus) ∈ domains u) :
    ∃ x : ℤ, (x : ZMod D.modulus) ∈ domains t ∧
      Forces e D domains 1 s x c (2*s) y (!c) := by
  let a := D.centre t
  obtain ⟨f,hf,hc,hz⟩ := anchor_in_progression ho (2*D.modulus) (by have := D.positive; omega) (2*a-y) c
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz.symm
  push_cast at hj
  have hx : ((a+D.modulus*j:ℤ):ZMod D.modulus) ∈ domains t := by simpa [a] using hdom t
  have hf' : 2*(a+D.modulus*j)-y = f := by linear_combination -hj
  refine ⟨a+D.modulus*j, hx, (test_on_edge hedge hlevel hx hy ?_ ?_).1⟩ <;> rwa [hf']

private theorem to_four (ho : UniformAnchorOrder e)
    (hdom : ∀ t, (D.centre t : ZMod D.modulus) ∈ domains t) (hop : D.opposed = true)
    {K : ℕ} {a : ℤ} {c : Bool}
    (hbase : ∀ b : ℤ, (b : ZMod D.modulus) ∈ domains .base → Forces e D domains K 1 a c 1 b c)
    {v : ℤ} (hv : (v : ZMod D.modulus) ∈ domains .base) :
    Forces e D domains (K+2) 1 a c 4 v c := by
  obtain ⟨y, hy, h₂⟩ := exists_test_to ho hdom (s := 2) (Edge.back hop c) (Or.inr ⟨rfl,rfl⟩) hv
  obtain ⟨x, hx, h₁⟩ := exists_test_to ho hdom (s := 1) (Edge.out c) (Or.inl ⟨rfl,rfl⟩) hy
  simpa using ((hbase x hx).trans h₁).trans h₂

private theorem to_level (ho : UniformAnchorOrder e)
    (hdom : ∀ t, (D.centre t : ZMod D.modulus) ∈ domains t)
    {K : ℕ} {a : ℤ} {c : Bool}
    (hbase : ∀ b : ℤ, (b : ZMod D.modulus) ∈ domains .base → Forces e D domains K 1 a c 1 b c)
    {s v : ℤ} {t : Site} (hl : D.AtLevel s t) (hv : (v : ZMod D.modulus) ∈ domains t) :
    Forces e D domains (K+3) 1 a c s v (if s = 2 then !c else c) := by
  rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,d,rfl⟩ | ⟨rfl,hop,rfl⟩
  · simpa using (hbase v hv).mono (show K ≤ K+3 by omega)
  · by_cases same : middle D.opposed d = middle D.opposed c
    · rw [same] at hv
      obtain ⟨x, hx, path⟩ := exists_test_to ho hdom (s := 1) (Edge.out c) (Or.inl ⟨rfl,rfl⟩) hv
      simpa using ((hbase x hx).trans path).mono (show K+1 ≤ K+3 by omega)
    · have hop : D.opposed = true := by
        cases h : D.opposed <;> simp_all [middle]
      have flip : d = !c := by cases d <;> cases c <;> simp_all [middle]
      subst d
      obtain ⟨z, hz, _, path⟩ := exists_test ho hdom (s := 2) (Edge.back hop (!c)) (Or.inr ⟨rfl,rfl⟩) hv
      simp only [Bool.not_not] at path
      simpa using (to_four ho hdom hop hbase hz).trans path
  · simpa using (to_four ho hdom hop hbase hv).mono (show K+2 ≤ K+3 by omega)

/-- A uniformly bounded set of fixed tests compares the colour at an arbitrary
designated affine form to the colour of the base word. -/
theorem uniform_level_comparisons (ho : UniformAnchorOrder e) :
    ∃ K : ℕ, ∀ (D : Cells) (domains : Site → Set (ZMod D.modulus)),
      (∀ t, (D.centre t : ZMod D.modulus) ∈ domains t) →
      ∀ (s v : ℤ) (t : Site), D.AtLevel s t → (v : ZMod D.modulus) ∈ domains t →
      ∃ ts : List (AnchorTest e D domains), ts.length ≤ K ∧
        ∀ W : ℤ → ℤ → Bool, (∀ t ∈ ts, t.Passes W) →
          W s v = (if s = 2 then !(W 1 (D.centre .base)) else W 1 (D.centre .base)) := by
  obtain ⟨k, h⟩ := uniform_base_comparisons ho
  refine ⟨2*(k+3), ?_⟩
  intro D dom hd s v t hl hv
  have hbase (c : Bool) (b : ℤ) (hb : (b : ZMod D.modulus) ∈ dom .base) :
      Forces e D dom k 1 (D.centre .base) c 1 b c := by
    obtain ⟨ts, hn, heq⟩ := h D dom hd _ _ (hd .base) hb
    exact ⟨ts, hn, fun W hp hc ↦ (heq W hp).symm.trans hc⟩
  obtain ⟨u, hu, fu⟩ := to_level ho hd (hbase false) hl hv
  obtain ⟨v, hv, fv⟩ := to_level ho hd (hbase true) hl hv
  refine ⟨u++v, by simp only [List.length_append]; omega, fun W hpass ↦ ?_⟩
  cases hw : W 1 (D.centre .base) with
  | false => exact fu W (fun t ht ↦ hpass t (List.mem_append_left _ ht)) hw
  | true => exact fv W (fun t ht ↦ hpass t (List.mem_append_right _ ht)) hw

end
end Submission.Lib.WideBandAnchorPaths

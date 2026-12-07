import Submission.Obl.Piccirillo__shearedBandToGrid.Univalence
import Submission.Obl.Piccirillo__shearedBandToGrid.Drawing

namespace Submission.Obl.Piccirillo__shearedBandToGrid.Mesh

open Set MeshKnots

def det (a b c : VertexRow) : ℤ :=
  (b.1*a.2.2-a.1*b.2.2)*(c.2.1*a.2.2-a.2.1*c.2.2) -
  (b.2.1*a.2.2-a.2.1*b.2.2)*(c.1*a.2.2-a.1*c.2.2)

theorem area_pos {a b c : VertexRow} (ha : 0 < a.2.2) (hb : 0 < b.2.2) (hc : 0 < c.2.2)
    (h : 0 < det a b c) : 0 < area (planar a) (planar b) (planar c) := by
  have e : area (planar a) (planar b) (planar c) * ((a.2.2 : ℚ)^2 * b.2.2 * c.2.2) =
      (det a b c : ℚ) := by
    unfold area planar det
    push_cast
    field_simp [Nat.ne_of_gt ha,Nat.ne_of_gt hb,Nat.ne_of_gt hc]
  apply pos_of_mul_pos_left (e.symm ▸ (show (0:ℚ) < det a b c by exact_mod_cast h))
  positivity

def window : Window := ⟨-262144,262144,-262144,262144⟩

def within (s : VertexRow) : Bool :=
  let n : ℤ := 262144*s.2.2
  decide (0 < s.2.2 ∧ -n < s.1 ∧ s.1 < n ∧ -n < s.2.1 ∧ s.2.1 < n)

theorem within_sound {s : VertexRow} (h : within s = true) : planar s ∈ window.inside := by
  obtain ⟨hd,hx,hX,hy,hY⟩ := of_decide_eq_true h
  have hd' : (0:ℚ) < s.2.2 := by exact_mod_cast hd
  change ((-262144 : ℚ) < s.1/(s.2.2 : ℚ) ∧ s.1/(s.2.2 : ℚ) < 262144) ∧
    (-262144 : ℚ) < s.2.1/(s.2.2 : ℚ) ∧ s.2.1/(s.2.2 : ℚ) < 262144
  simp only [lt_div_iff₀ hd',div_lt_iff₀ hd',neg_mul]
  exact_mod_cast (And.intro (And.intro hx hX) (And.intro hy hY))

def faceTest (p q : ℕ → VertexRow) (f : Face) : Bool :=
  decide (0 < (p f.a).2.2 ∧ 0 < (p f.b).2.2 ∧ 0 < (p f.c).2.2 ∧ 0 < det (p f.a) (p f.b) (p f.c)) &&
  ((f.ids.all (fun i => p i == q i)) || (f.ids.all (fun i => within (p i))))

theorem properties {p q : ℕ → VertexRow} {fs : List Face} (h : fs.all (faceTest p q) = true) :
    Positive fs (planar ∘ p) ∧ FixedBorder window fs (planar ∘ p) (planar ∘ q) := by
  have each := List.all_eq_true.mp h
  constructor
  · intro f hf
    obtain ⟨a,b,c,k⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (each f hf)).1
    exact area_pos a b c k
  · intro f hf
    have k := (Bool.and_eq_true_iff.mp (each f hf)).2
    simp only [Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at k
    exact k.imp (fun e i hi => congrArg planar (e i hi)) (fun w i hi => within_sound (w i hi))

end Submission.Obl.Piccirillo__shearedBandToGrid.Mesh

import SemiBaxter.Raw
import SemiBaxter.Distribution

/-!
A gap statistic defined purely by the original patterns. Append a new
largest letter for p2143/p2413 or a new smallest letter for p1423/p3214.
Different gaps give different words since the extremum is new.
-/

noncomputable section
namespace SemiBaxter
open Classical Family Pattern

def newLetter (p : Pattern) (n : ℕ) : ℕ :=
  match p with
  | p2143 | p2413 => n + 1
  | p1423 | p3214 => 0

def Inserts (z : ℕ) (w v : Word) : Prop :=
  ∃ l r, w = l ++ r ∧ v = l ++ z :: r

def extensions (p : Pattern) (n : ℕ) (w : Word) : Finset Word :=
  let z := newLetter p n
  ((z :: w).permutations.toFinset).filter (fun v => Inserts z w v ∧ ¬ occurs p v)

def sites (p : Pattern) (n : ℕ) (w : Word) : ℕ := (extensions p n w).card

variable {p : Pattern} {n z : ℕ} {w v : Word}

theorem Inserts.perm (h : Inserts z w v) : v.Perm (z :: w) := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact List.perm_middle

theorem Inserts.reverse (h : Inserts z w v) : Inserts z w.reverse v.reverse := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨r.reverse,l.reverse,by simp,by simp⟩

theorem Inserts.orient (h : Inserts z w v) (p : Pattern) :
    Inserts z (SemiBaxter.orient p w) (SemiBaxter.orient p v) := by
  cases p <;> first | exact h | exact h.reverse

theorem extension_iff :
    v ∈ extensions p n w ↔ Inserts (newLetter p n) w v ∧ ¬ occurs p v := by
  simp only [extensions, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  exact ⟨fun h => h.2, fun h => ⟨h.1.perm,h⟩⟩

theorem new_high (p : Pattern) (n : ℕ) : Extreme (family p) (newLetter p n) (List.range' 1 n) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
  cases p <;> simp only [family, high, newLetter, one_mul] <;> omega

theorem direct_children {f : Family} {s : Side} (hw : Avoid f s w) (hz : Extreme f z w) :
    v ∈ children f s z w ↔ Inserts z w v ∧ Avoid f s v := by
  rw [child_mem]
  constructor
  · rintro ⟨l,r,rfl,hg,rfl⟩
    exact ⟨⟨l,r,rfl,rfl⟩,(insert_iff hz).mpr ⟨hw,hg⟩⟩
  · rintro ⟨⟨l,r,rfl,rfl⟩,ha⟩
    exact ⟨l,r,rfl,((insert_iff hz).mp ha).2,rfl⟩

theorem gaps_length {α β : Type} (G : List α → List α → β) (p w : List α) :
    (gaps (fun a b => [G a b]) p w).length = w.length + 1 := by
  induction w generalizing p with
  | nil => rfl
  | cons x w ih => simp [gaps,ih]

theorem children_length {f : Family} (s : Side) (hz : Extreme f z w) (hd : w.Nodup) :
    (children f s z w).length = score f w + 1 := by
  rw [← List.length_map (f := tape f), children_track s hd hz, nextBits,
    gaps_length, score]

theorem sites_catalogue (hw : w ∈ catalogue (family p) (side p) n) :
    sites p n (orient p w) = score (family p) w + 1 := by
  obtain ⟨hp,ha⟩ := catalogue_mem.mp hw
  have hz := (new_high p n).perm hp
  have hd : w.Nodup := hp.symm.nodup
    ((source_perm (family p) n).nodup (source_sorted (family p) n).nodup)
  have he : extensions p n (orient p w) =
      ((children (family p) (side p) (newLetter p n) w).map (orient p)).toFinset := by
    ext v
    rw [extension_iff, avoid_iff, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hi,hv⟩
      have hh := hi.orient p
      rw [orient_twice] at hh
      exact ⟨orient p v,(direct_children ha hz).mpr ⟨hh,hv⟩,orient_twice _ _⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨hi,hv⟩ := (direct_children ha hz).mp hu
      rw [orient_twice]
      exact ⟨hi.orient p,hv⟩
  rw [sites, he, List.toFinset_card_of_nodup ((children_nodup hz _).map (orient_inj _)),
    List.length_map, children_length _ hz hd]

end SemiBaxter

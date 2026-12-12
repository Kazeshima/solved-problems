import ConvexLarge.Cells
import ConvexLarge.Slots
import Mathlib.Algebra.BigOperators.Fin

/-! Split a table into consecutive rows of length C. Each row
describes the ordered exits for one incoming slot. -/
namespace ConvexLarge
open List

def segment (C i : ℕ) (u : List ℕ) := (u.drop (i*C)).take C

variable {K C D S : ℕ} {u w : List ℕ}

theorem segment_count (C S j : ℕ) (u : List ℕ) :
    (∑ i : Fin S, (segment C i.val u).count j) = (u.take (S*C)).count j := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Fin.sum_univ_castSucc, Nat.succ_mul, take_add, count_append]
    exact congrArg (· + (segment C S u).count j) ih

theorem segment_restore (h : ∀ i : Fin S, segment C i.val u=segment C i.val w) :
    u.take (S*C)=w.take (S*C) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Nat.succ_mul,take_add,take_add,ih (fun i => h i.castSucc)]
    exact congrArg (w.take (S*C) ++ ·) (h (Fin.last S))

abbrev Layer (K C D : ℕ) := Table K C (2*D+1)

def row (t : Layer K C D) (i : Slot D) :=
  (segment C i.val t.val).map (Fin.ofNat' (2*D+1))

theorem row_length (t : Layer K C D) (i : Slot D) : (row t i).length=C := by
  have hh := Nat.mul_le_mul_right C (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hh
  rw [row,length_map,segment,length_take,length_drop,table_length,min_eq_left (by omega)]

theorem row_values (hC : 0 < C) (t : Layer K C D) (i : Slot D) :
    (row t i).map Fin.val=segment C i.val t.val := by
  rw [row,map_map]
  apply Eq.trans _ (map_id' _)
  apply map_inj_left.mpr
  intro x hx
  have hh := (drop_sublist _ _).subset ((take_sublist _ _).subset hx)
  exact Nat.mod_eq_of_lt (table_lt hC t x hh)

theorem row_balance (hC : 0 < C) (t : Layer K C D) (j : Slot D) :
    (∑ i : Slot D, (row t i).count j) = C := by
  have hh (i : Slot D) : (row t i).count j=(segment C i.val t.val).count j.val := by
    rw [← row_values hC,count_map_of_injective _ _ Fin.val_injective]
  simp_rw [hh]
  rw [segment_count,take_of_length_le (table_length t).le]
  exact table_count hC t j.isLt

theorem row_restore (hC : 0 < C) {t s : Layer K C D} (h : ∀ i, row t i=row s i) : t=s := by
  have hh (i : Slot D) : segment C i.val t.val=segment C i.val s.val := by
    rw [← row_values hC,← row_values hC,h]
  have he := segment_restore hh
  rw [take_of_length_le (table_length t).le,take_of_length_le (table_length s).le] at he
  exact Subtype.ext he

theorem row_legal (hC : 0 < C) {t : Layer K C D} {i j : Slot D} (h : j ∈ row t i) :
    j.val ≤ i.val+K := by
  have hh := mem_map_of_mem (f:=Fin.val) h
  rw [row_values hC,segment,mem_take_iff_getElem] at hh
  obtain ⟨b,hb,he⟩ := hh
  rw [getElem_drop] at he
  rw [← he]
  apply le_trans (table_position hC t _ _)
  rw [Nat.mul_comm i.val, Nat.mul_add_div hC, Nat.div_eq_of_lt (by omega), add_zero]

end ConvexLarge

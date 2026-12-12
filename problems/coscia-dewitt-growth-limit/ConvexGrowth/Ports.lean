import Mathlib.Data.List.Basic

/-! Arrange fragments in one circular list starting just after a
designated low-low fragment. A port is high exactly when true. -/
namespace ConvexGrowth

abbrev Port := Bool × Bool

def tag (p : Port) := p.1.toNat + p.2.toNat

def joins : Bool → List Port → ℕ
  | b, [] => b.toNat
  | b, (x,y)::p => (if b=x then 0 else 1) + joins y p

def alternate (b : Bool) : ℕ → List Port
  | 0 => []
  | n+1 => (b,!b) :: alternate (!b) n

def paired (b : Bool) (n : ℕ) := List.replicate n (b,b)

def order (l h : ℕ) : ℕ → List Port
  | 0 => paired false l ++ paired true h
  | m+1 => paired false l ++ (false,true)::(paired true h ++ alternate true m)

theorem alternate_spec (m : ℕ) (b : Bool) :
    (alternate b m).map tag = List.replicate m 1 ∧ joins b (alternate b m) = (b.toNat+m)%2 := by
  induction m generalizing b with
  | zero => cases b <;> simp [alternate,joins]
  | succ m ih =>
    obtain ⟨hl,hr⟩ := ih (!b)
    rw [alternate,List.map_cons,hl,joins,hr,List.replicate_succ]
    cases b <;> simp [tag] <;> omega

theorem paired_join (n : ℕ) (p : List Port) (b : Bool) :
    joins b (paired b n ++ p) = joins b p := by
  unfold paired
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,joins,ih]

theorem paired_type (n : ℕ) (b : Bool) :
    (paired b n).map tag = List.replicate n (2*b.toNat) := by
  cases b <;> simp [paired,tag]

theorem order_type (l h m : ℕ) :
    (order l h m).map tag =
      List.replicate l 0 ++
        (if m=0 then List.replicate h 2
         else 1::(List.replicate h 2 ++ List.replicate (m-1) 1)) := by
  cases m with
  | zero => simp [order,paired_type]
  | succ m => simp [order,paired_type,(alternate_spec m true).1,tag]

theorem port_count (l h m : ℕ) :
    joins false (order l h m) = if m=0 then (if h=0 then 0 else 2) else m%2 := by
  cases m with
  | zero =>
    rw [order,paired_join]
    cases h with
    | zero => rfl
    | succ h =>
      have hh := paired_join h [] true
      simp only [List.append_nil] at hh
      simp [paired] at hh
      simp [paired,List.replicate_succ,joins,hh]
  | succ m =>
    rw [order,paired_join,joins,paired_join,(alternate_spec m true).2]
    simp [Nat.add_comm]

end ConvexGrowth

import Transition.Pay

/-!
# A doubled y at a chosen position

We pay for u gaps among a leading copies of x. The unspent y's
are put in the (b+1)-st such gap, so that the alternating prefix
stops with two consecutive copies of y.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

theorem Tight.boost (h : Tight y V W p d) (hx : x≠y) (g : Nat) :
    Tight y (x::V) (run y (g+1)++x::W) (g+1+p) (1+d) := by
  simpa [occupied] using h.gap 0 (g+1) x hx

theorem Tight.early (h : Tight y V W p d) (hx : x≠y) (ha : i≤a) :
    ∃ S, Tight y (run x a++V) S (i+p) (i+d) := by
  induction a generalizing i with
  | zero =>
    have : i=0 := by omega
    exact ⟨W,by simpa [this] using h⟩
  | succ a ih =>
    rw [run_succ,List.cons_append]
    cases i with
    | zero =>
      obtain ⟨T,hT⟩ := ih (i:=0) (by omega)
      exact ⟨x::T,by simpa [occupied] using hT.gap 0 0 x hx⟩
    | succ i =>
      obtain ⟨S,hS⟩ := ih (i:=i) (by omega)
      exact ⟨_,by simpa [Nat.succ_add,Nat.add_comm 1] using hS.boost hx 0⟩

theorem Tight.double (h : Tight y V W p d) (hx : x≠y) (ha : i≤a)
    (hb : b<i) (hg : 0<g) :
    ∃ S F, y::S=zig x y b++y::y::F ∧
      Tight y (run x a++V) (y::S) (i+p+g) (i+d) := by
  induction b generalizing i a with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      cases i with
      | zero => omega
      | succ i =>
        cases g with
        | zero => omega
        | succ g =>
          obtain ⟨S,hS⟩ := h.early hx (by omega : i ≤ a)
          refine ⟨y::(run y g++x::S),run y g++x::S,rfl,?_⟩
          rw [show i+1+p+(g+1)=g+1+1+(i+p) by omega,show i+1+d=1+(i+d) by omega]
          simpa [run_succ] using hS.boost hx (g+1)
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨S,F,hf,hS⟩ := ih (by omega : i ≤ a) (by omega)
        refine ⟨x::y::S,F,by simp [zig,←hf],?_⟩
        rw [show i+1+p+g=1+(i+p+g) by omega,show i+1+d=1+(i+d) by omega]
        simpa [run_succ] using hS.boost hx 0

variable [DecidableEq α]

theorem tight_exact_count (y : α) (V : List α) (h : d≤other y V) :
    ∃ S, Tight y V S d d := by
  cases d with
  | zero => exact ⟨V,Tight.plain y V⟩
  | succ d => exact Tight.make y V (Nat.succ_pos d) (Nat.le_refl _) h

theorem tight_first (y : α) (V : List α) (hv : V.head?≠some y)
    (hd : 0<d) (hq : d≤q) (ht : d≤other y V) :
    ∃ S, Tight y V (y::S) q d := by
  cases V with
  | nil => simp [other] at ht; omega
  | cons z V =>
    have hz : z≠y := fun h => hv (by simp [h])
    simp [other,hz] at ht
    obtain ⟨S,hS⟩ := tight_exact_count y V (by omega : d-1≤other y V)
    refine ⟨run y (q-d)++z::S,?_⟩
    have hh := hS.boost hz (q-d)
    rw [show q-d+1+(d-1)=q by omega,show 1+(d-1)=d by omega,run_succ] at hh
    exact hh

end Hughes.Gap.Transition

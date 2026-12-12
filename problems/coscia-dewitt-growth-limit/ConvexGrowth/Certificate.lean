import ConvexGrowth.Restricted

/-! A sequence of rounded powers of the adjacency matrix is bounded by
the unrounded count of paths back to the root. The final coordinatewise
inequality gives a lower bound for arbitrarily large return counts. -/
namespace ConvexGrowth.Window

def Iterates (E : Edges) (l : ℕ) (u : ℕ → State → ℕ) :=
  (∀ s, u 0 s = if s=root then 1 else 0) ∧
  ∀ i < l, ∀ s, u (i+1) s ≤ mulAdj E (u i) s

def Certificate (E : Edges) (l a b : ℕ) (u : ℕ → State → ℕ) :=
  Iterates E l u ∧ 0 < u l root ∧ ∀ s, a * u l s ≤ b * mulAdj E (u l) s

variable {E : Edges} {u : ℕ → State → ℕ} {l n a b k W : ℕ}

theorem Iterates.ways_bound (hh : Iterates E l u) (hn : n ≤ l) (s : State) :
    u n s ≤ (ways E n s).card := by
  induction n generalizing s with
  | zero =>
    rw [hh.1,ways]
    split <;> simp
  | succ n ih =>
    rw [ways_succ]
    exact (hh.2 _ hn s).trans (Finset.sum_le_sum (fun _ _ => ih (by omega) _))

theorem Certificate.walk_bound (hc : Certificate E l a b u) (n : ℕ) (s : State) :
    a^n * u l s ≤ b^n * (ways E (l+n) s).card := by
  induction n generalizing s with
  | zero => simpa using hc.1.ways_bound le_rfl s
  | succ n ih =>
    rw [pow_succ,Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ (hc.2.2 s))
    rw [← Nat.mul_assoc,Nat.mul_comm (a^n) b,Nat.mul_assoc,Nat.add_succ l n,
      ways_succ,pow_succ',Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    unfold mulAdj
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => ih _

theorem certificate_count (he : Subgraph k W E) (hc : Certificate E l a b u) (n : ℕ) :
    a^n ≤ b^n * returnCount k W (l+n) := by
  have hh : a^n ≤ a^n * u l root := by
    simpa using Nat.mul_le_mul_left (a^n) (show 1 ≤ u l root from hc.2.1)
  exact (hh.trans (hc.walk_bound _ _)).trans (Nat.mul_le_mul_left _ (ways_le he _))

theorem certificate_growth (hk : k ≥ 3) (he : Subgraph k W E) (hc : Certificate E l a b u)
    (hb : 0 < b) (hl : 0 < l) : (a:ℝ) / b ≤ rate k := by
  have h₀ : 0 < rate k := lt_trans zero_lt_one (one_lt_rate hk)
  have h₁ : 0 < (b:ℝ) := by exact_mod_cast hb
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (rate k ^ l) ((one_lt_div h₀).mpr h)
  have hh := (certificate_count he hc n).trans (Nat.mul_le_mul_left _ (return_le k W (l+n)))
  have ht := (to_repeat (overlap_copies k (by omega : 0 < l+n))).bound hk
  rw [div_pow,lt_div_iff₀ (by positivity),div_pow,lt_div_iff₀ (by positivity)] at hn
  rw [← pow_add,mul_comm] at hn
  have hh' : (a:ℝ)^n ≤ (b:ℝ)^n * (frameCount k (l+n+2):ℝ) := by exact_mod_cast hh
  exact not_lt.mpr (hh'.trans (mul_le_mul_of_nonneg_left ht (by positivity))) hn

theorem k3_certificate {v : ℕ → State → ℕ}
    (he : Subgraph 3 18 E) (hc : Certificate E 256 2514114192 1000000000 v) :
    (2514114192:ℝ) / 1000000000 ≤ rate 3 := by
  exact_mod_cast certificate_growth (by decide) he hc (by decide) (by decide)

end ConvexGrowth.Window

import ConvexLarge.Banded
import ConvexLarge.Sort

/-! A displacement-constrained permutation gives a list of target
slots. Every slot occurs exactly C times. -/
namespace ConvexLarge
open List
open scoped Classical

noncomputable def tables (K C S : ℕ) :=
  (banded (K*C) (S*C)).image (List.map (· /C))

abbrev Table (K C S : ℕ) := ↥(tables K C S)

variable {K C S : ℕ} {u : List ℕ}

theorem mem_tables (t : Table K C S) :
    ∃ p, p ~ range (S*C) ∧ Banded (K*C) p ∧ p.map (· /C)=t.val := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp t.property
  exact ⟨p,(mem_banded.mp hp).1,(mem_banded.mp hp).2,he⟩

theorem tables_count (hC : 0 < C) (hS : K ≤ S) :
    (K*C+1)^((S-K)*C)*(K*C).factorial ≤ Fintype.card (Table K C S)*C.factorial^S := by
  let f : ↥(banded (K*C) (S*C)) → Table K C S × Bins C (S*C) := fun p =>
    (⟨_,Finset.mem_image_of_mem _ p.property⟩,binsOf C (mem_banded.mp p.property).1)
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (sort_injective _ _ (congrArg Subtype.val (Prod.mk.inj he).1)
      (Prod.mk.inj he).2)
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,bins_card hC,Nat.mul_div_cancel _ hC,
    Nat.mul_mod_left,Nat.factorial_zero,mul_one,Fintype.card_coe] at hh
  rw [Nat.sub_mul]
  exact (banded_count (Nat.mul_le_mul_right _ hS)).trans hh

theorem table_length (t : Table K C S) : t.val.length=S*C := by
  obtain ⟨p,hp,_,he⟩ := mem_tables t
  rw [← he,length_map,hp.length_eq,length_range]

theorem table_lt (hC : 0 < C) (t : Table K C S) (x : ℕ) (hx : x ∈ t.val) : x < S := by
  obtain ⟨p,hp,_,he⟩ := mem_tables t
  rw [← he] at hx
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  exact (Nat.div_lt_iff_lt_mul hC).mpr (mem_range.mp (hp.mem_iff.mp hz))

theorem count_image_div (p : List ℕ) (C i : ℕ) :
    (p.map (· /C)).count i=(bucket C i p).length := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [map_cons,count_cons,ih]
    by_cases h : x/C=i <;> simp [bucket,h]

theorem table_count (hC : 0 < C) (t : Table K C S) {i : ℕ} (hi : i < S) :
    t.val.count i=C := by
  obtain ⟨p,hp,_,he⟩ := mem_tables t
  rw [← he,count_image_div,(bucket_perm hp _ _).length_eq]
  exact bucket_size hC (by rwa [Nat.mul_div_cancel _ hC])

theorem table_position (hC : 0 < C) (t : Table K C S) (i : ℕ) (hi : i < t.val.length) :
    t.val[i] ≤ i/C+K := by
  obtain ⟨p,_,hb,he⟩ := mem_tables t
  have hp : i < p.length := by simpa [← he] using hi
  simp only [← he,getElem_map]
  apply le_trans (Nat.div_le_div_right (hb _ hp))
  rw [Nat.add_mul_div_right _ _ hC]

end ConvexLarge

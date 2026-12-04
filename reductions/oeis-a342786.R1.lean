import OMAStatements.S_oeis_a342786

-- Reduction oeis-a342786.R1 of A342786: a(n) = position in A342753 of the base-2 representation of n.
-- Credit: @z7Bri
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a342786_R1

def H1 : Prop :=
  Set.BijOn (fun n => (Nat.digits 2 n).reverse) (Set.Ici 1)
    {L : List ℕ | L.head? = some 1 ∧ ∀ d ∈ L, d = 0 ∨ d = 1}

def H2 : Prop :=
  Set.BijOn (fun k => OMA.S_oeis_a342786.w (3 * k)) (Set.Ici 1)
      {L : List ℕ | L.head? = some 1 ∧ ∀ d ∈ L, d = 0 ∨ d = 1} ∧
    ∀ m : ℕ, 1 ≤ m → (OMA.S_oeis_a342786.w m).head? = some 1 → 3 ∣ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342786.main := by
  rintro h1 ⟨h2, hdiv⟩
  have hspec : ∀ n ∈ Set.Ici 1,
      OMA.S_oeis_a342786.a n / 3 ∈ Set.Ici 1 ∧
      OMA.S_oeis_a342786.w (3 * (OMA.S_oeis_a342786.a n / 3)) = (Nat.digits 2 n).reverse := by
    intro n hn
    have hL : (Nat.digits 2 n).reverse ∈ {L : List ℕ | L.head? = some 1 ∧ ∀ d ∈ L, d = 0 ∨ d = 1} :=
      h1.mapsTo hn
    obtain ⟨k, hk, hwk⟩ := h2.surjOn hL
    have hne : {m : ℕ | 1 ≤ m ∧ OMA.S_oeis_a342786.w m = (Nat.digits 2 n).reverse}.Nonempty :=
      ⟨3 * k, by simp only [Set.mem_Ici] at hk; omega, hwk⟩
    have hmem := Nat.sInf_mem hne
    change 1 ≤ OMA.S_oeis_a342786.a n ∧
      OMA.S_oeis_a342786.w (OMA.S_oeis_a342786.a n) = (Nat.digits 2 n).reverse at hmem
    have hhead : (OMA.S_oeis_a342786.w (OMA.S_oeis_a342786.a n)).head? = some 1 := by
      rw [hmem.2]
      exact hL.1
    have hd : 3 ∣ OMA.S_oeis_a342786.a n := hdiv _ hmem.1 hhead
    have hmul : 3 * (OMA.S_oeis_a342786.a n / 3) = OMA.S_oeis_a342786.a n :=
      Nat.mul_div_cancel' hd
    refine ⟨?_, ?_⟩
    · change 1 ≤ OMA.S_oeis_a342786.a n / 3
      omega
    · rw [hmul, hmem.2]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact (hspec n hn).1
  · intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq ⊢
    apply h1.injOn hn₁ hn₂
    dsimp only
    rw [← (hspec n₁ hn₁).2, ← (hspec n₂ hn₂).2, heq]
  · intro k hk
    have hL : OMA.S_oeis_a342786.w (3 * k) ∈
        {L : List ℕ | L.head? = some 1 ∧ ∀ d ∈ L, d = 0 ∨ d = 1} :=
      h2.mapsTo hk
    obtain ⟨n, hn, hdn⟩ := h1.surjOn hL
    refine ⟨n, hn, ?_⟩
    apply h2.injOn (hspec n hn).1 hk
    dsimp only at hdn ⊢
    rw [(hspec n hn).2, hdn]

end OMA.R_oeis_a342786_R1

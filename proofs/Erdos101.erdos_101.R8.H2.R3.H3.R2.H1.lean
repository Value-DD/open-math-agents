import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R8.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R8.H2.R3.H3.R2

/-! RESEARCH ATTEMPT (local). Averaging over all 4-colourings of P: exactly 24*4^(|P|-4) colourings are injective on a given 4-point set, so summing over colourings, the number of lines u whose 4 points get 4 distinct colours averages 24/256 = 3/32 of |U|; a colouring at least this good exists, and its colour classes P0..P3 meet each such line exactly once. -/

namespace OMA.Colour4

theorem inj_card_one {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.card = 4) (c : α → Fin 4)
    (hinj : Function.Injective (fun x : S => c x)) (j : Fin 4) :
    (S.filter (fun x => c x = j)).card = 1 := by
  have hinjOn : Set.InjOn c S := fun x hx y hy h => by
    have := @hinj ⟨x, hx⟩ ⟨y, hy⟩ h
    simpa using this
  have himg : (S.image c).card = 4 := by rw [Finset.card_image_of_injOn hinjOn, hS]
  have huniv : S.image c = Finset.univ := Finset.eq_univ_of_card _ (by simpa using himg)
  have hj : j ∈ S.image c := by rw [huniv]; exact Finset.mem_univ _
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, h⟩; exact hinjOn hy hx h
  · rintro rfl; exact ⟨hx, rfl⟩

theorem count_inj {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.card = 4) :
    (Finset.univ.filter (fun c : α → Fin 4 => Function.Injective (fun x : S => c x))).card
      = 24 * 4 ^ (Fintype.card α - 4) := by
  rw [← Fintype.card_subtype]
  let e := Equiv.piEquivPiSubtypeProd (fun a : α => a ∈ S) (fun _ => Fin 4)
  have e2 : {c : α → Fin 4 // Function.Injective (fun x : S => c x)} ≃
      {f : (S → Fin 4) // Function.Injective f} × ({a // a ∉ S} → Fin 4) :=
    (e.subtypeEquiv (p := fun c : α → Fin 4 => Function.Injective (fun x : S => c x))
      (q := fun s => Function.Injective s.1) (fun c => Iff.rfl)).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun f : S → Fin 4 => Function.Injective f))
  rw [Fintype.card_congr e2, Fintype.card_prod,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_subtype_compl]
  simp [hS]

theorem card_bridge {β : Type*} (P : Finset β) (q : β → Prop) [DecidablePred q] :
    (Finset.univ.filter (fun x : P => q x.1)).card = (P.filter q).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

theorem avg {α ι : Type*} [Fintype α] [DecidableEq α] (U : Finset ι) (S : ι → Finset α)
    (hS : ∀ u ∈ U, (S u).card = 4) :
    ∃ c : α → Fin 4, (3:ℝ)/32 * U.card ≤
      ((U.filter (fun u => Function.Injective (fun x : S u => c x))).card : ℝ) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
  · exact ⟨fun _ => 0, by simp⟩
  have hn : 4 ≤ Fintype.card α := by rw [← hS u0 hu0]; exact Finset.card_le_univ _
  have hsumN : ∑ c : α → Fin 4, (U.filter (fun u => Function.Injective (fun x : S u => c x))).card
      = U.card * (24 * 4 ^ (Fintype.card α - 4)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones U, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← count_inj (S u) (hS u hu), Finset.card_filter, one_mul]
  have hsum : ∑ c : α → Fin 4, ((U.filter (fun u => Function.Injective (fun x : S u => c x))).card : ℝ)
      = U.card * (24 * 4 ^ (Fintype.card α - 4)) := by
    exact_mod_cast hsumN
  by_contra hcon
  push Not at hcon
  have hlt : ∑ c : α → Fin 4, ((U.filter (fun u => Function.Injective (fun x : S u => c x))).card : ℝ)
      < ∑ c : α → Fin 4, (3:ℝ)/32 * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hcon c)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hlt
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 4 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  rw [hm, Nat.add_sub_cancel, nsmul_eq_mul] at hlt
  push_cast at hlt
  ring_nf at hlt
  exact lt_irrefl _ hlt

end OMA.Colour4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2.H1 := by
  classical
  intro P U hU
  let S : (EuclideanSpace ℝ (Fin 2)) → Finset P := fun u =>
    Finset.univ.filter (fun x : P => x.1 0 * u 0 + x.1 1 * u 1 = 1)
  have hS : ∀ u ∈ U, (S u).card = 4 := by
    intro u hu
    rw [← hU u hu]
    convert OMA.Colour4.card_bridge P (fun p : EuclideanSpace ℝ (Fin 2) => p 0 * u 0 + p 1 * u 1 = 1)
  obtain ⟨c, hc⟩ := OMA.Colour4.avg U S hS
  let c' : EuclideanSpace ℝ (Fin 2) → Fin 4 := fun p => if h : p ∈ P then c ⟨p, h⟩ else 0
  have key : ∀ u : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 4,
      ((P.filter (fun p => c' p = j)).filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card
        = ((S u).filter (fun x => c x = j)).card := by
    intro u j
    rw [Finset.filter_filter, ← OMA.Colour4.card_bridge]
    congr 1
    ext x
    simp [S, c', and_comm]
  have hdis : ∀ i j : Fin 4, i ≠ j →
      Disjoint (P.filter (fun p => c' p = i)) (P.filter (fun p => c' p = j)) := by
    intro i j hij
    refine Finset.disjoint_filter.2 (fun p _ h1 h2 => hij ?_)
    rw [← h1, ← h2]
  refine ⟨P.filter (fun p => c' p = 0), P.filter (fun p => c' p = 1),
    P.filter (fun p => c' p = 2), P.filter (fun p => c' p = 3),
    U.filter (fun u => Function.Injective (fun x : S u => c x)),
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    hdis 0 1 (by decide), hdis 0 2 (by decide), hdis 0 3 (by decide),
    hdis 1 2 (by decide), hdis 1 3 (by decide), hdis 2 3 (by decide), hc, ?_⟩
  intro u hu
  rw [Finset.mem_filter] at hu
  have h4 := hS u hu.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [key]; exact OMA.Colour4.inj_card_one (S u) h4 c hu.2 _)

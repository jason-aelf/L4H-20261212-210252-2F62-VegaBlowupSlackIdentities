import Target

open scoped BigOperators

noncomputable def VegaCounting.indicator (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem VegaCounting.sum_indicator {n : ℕ} (p : Fin n → Prop) :
    (∑ u, VegaCounting.indicator (p u)) = ({u | p u}.ncard : ℚ) := by
  classical
  unfold VegaCounting.indicator
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card]
  have he : (Set.toFinite {u | p u}).toFinset = Finset.univ.filter p := by
    ext u
    simp
  rw [he]

-- Count adjacencies from a single vertex to the six cycle classes.
theorem VegaCounting.cycle_count {i : ℕ} (dY dR : Bool) (w : VegaVertex i)
    (hw : VegaAllowed dY dR w) :
    VegaCounting.indicator (VegaAdj dY dR (.cycleX .red) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleY .red) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleX .blue) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleY .blue) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleX .green) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleY .green) w) =
      2 + VegaCounting.indicator (w = .apexX) + VegaCounting.indicator (w = .apexY) := by
  classical
  cases w with
  | cycleX c | cycleY c =>
    cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaCounting.indicator]
  | _ =>
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaCounting.indicator] at *
    all_goals norm_num [hw]

-- Count the three adjacencies and the missed vertices of the other border colors.
theorem VegaCounting.border_count {i : ℕ} (dY dR : Bool) (c : VegaColor) (v w : VegaVertex i)
    (hv : VegaAllowed dY dR v) (hw : VegaAllowed dY dR w)
    (hc : VegaBorderColor v = some c) :
    VegaCounting.indicator (VegaAdj dY dR v w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleX c) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleY c) w) +
    VegaCounting.indicator
      ((VegaBorderColor w).isSome ∧ VegaBorderColor w ≠ some c ∧ ¬ VegaAdj dY dR v w) =
      1 + VegaCounting.indicator (VegaBorderColor w = some c) := by
  classical
  cases v <;> simp only [VegaBorderColor, Option.some.injEq, reduceCtorEq] at hc
  all_goals subst c
  all_goals
    cases w <;> simp [VegaAdj, VegaForward, VegaBorderColor, VegaCounting.indicator, hw, hv] at *
  all_goals
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator,
      hw, hv] at *
  all_goals split_ifs <;> norm_num <;> first | omega | solve_by_elim [Eq.symm]

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f hf
  classical
  refine ⟨?_, ?_⟩
  · have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
      (fun u _ => VegaCounting.cycle_count dY dR (f u) (hf.1 u))
    simp only [Finset.sum_add_distrib, VegaCounting.sum_indicator, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    unfold VegaColorSlack VegaSlack VegaDegree VegaClassSize
    linarith
  · intro c v hv hc
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
      (fun u _ => VegaCounting.border_count dY dR c v (f u) hv (hf.1 u) hc)
    simp only [Finset.sum_add_distrib, VegaCounting.sum_indicator, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    dsimp
    unfold VegaColorSlack VegaSlack VegaDegree VegaBorderSize
    linarith

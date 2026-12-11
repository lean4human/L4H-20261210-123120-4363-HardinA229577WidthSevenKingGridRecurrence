-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229577

open D5.S3.StatisticalMechanics.Potts.KingDefects

private def hardinA229577BondEquiv (n k : ℕ) :
    HardinA229577Bond n k ≃ KingGrid.Edge n k where
  toFun
    | .horizontal i j => .H i j
    | .vertical i j => .V i j
    | .diagonal i j => .D i j
    | .antidiagonal i j => .A i j
  invFun
    | .H i j => .horizontal i j
    | .V i j => .vertical i j
    | .D i j => .diagonal i j
    | .A i j => .antidiagonal i j
  left_inv := by intro e; cases e <;> rfl
  right_inv := by intro e; cases e <;> rfl

private theorem hardinA229577MonoBridge {n k : ℕ}
    (f : Fin n × Fin k → Fin 4) (e : HardinA229577Bond n k) :
    hardinA229577Mono f e ↔ KingGrid.mono f (hardinA229577BondEquiv n k e) := by
  cases e <;> rfl

private theorem hardinA229577OneDefectBridge {n k : ℕ}
    (f : Fin n × Fin k → Fin 4) :
    (∃! e, hardinA229577Mono f e) ↔ KingGrid.OneDefect f := by
  rw [KingGrid.oneDefect_iff]
  let bondEquiv := hardinA229577BondEquiv n k
  constructor
  · rintro ⟨e, he, huniq⟩
    refine ⟨bondEquiv e, (hardinA229577MonoBridge f e).mp he, ?_⟩
    intro d hd
    have hm : KingGrid.mono f (bondEquiv (bondEquiv.symm d)) := by
      simpa only [bondEquiv.apply_symm_apply] using hd
    have h : bondEquiv.symm d = e :=
      huniq _ ((hardinA229577MonoBridge f (bondEquiv.symm d)).mpr hm)
    calc
      d = bondEquiv (bondEquiv.symm d) := (bondEquiv.apply_symm_apply d).symm
      _ = bondEquiv e := congrArg (fun a => bondEquiv a) h
  · rintro ⟨e, he, huniq⟩
    have hm : KingGrid.mono f (bondEquiv (bondEquiv.symm e)) := by
      simpa only [bondEquiv.apply_symm_apply] using he
    refine ⟨bondEquiv.symm e, (hardinA229577MonoBridge f (bondEquiv.symm e)).mpr hm, ?_⟩
    intro d hd
    apply bondEquiv.injective
    calc
      bondEquiv d = e := huniq _ ((hardinA229577MonoBridge f d).mp hd)
      _ = bondEquiv (bondEquiv.symm e) := (bondEquiv.apply_symm_apply e).symm

private theorem hardinA229577CountBridge (n k : ℕ) :
    hardinA229577Count n k = KingGrid.T n k := by
  classical
  have hcanonical (f : Fin n × Fin k → Fin 4) :
      hardinA229577Canonical f ↔ KingGrid.normal f := Iff.rfl
  unfold hardinA229577Count KingGrid.T
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    hardinA229577OneDefectBridge, hcanonical]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  simpa only [hardinA229577CountBridge] using
    D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229577.result n hn

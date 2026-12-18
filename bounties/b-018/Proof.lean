import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

private theorem b018_approve_approved_eq
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalApprove m p member now = .ok p') :
    p'.approved = insertKeySorted member p.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem b018_reject_approved_eq
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject m p member now = .ok p') :
    p'.approved = removeKey member p.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem b018_reject_status_ne_approved
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject m p member now = .ok p') :
    ∀ ts, p'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro ts' hcon
      dsimp only at hcon
      split at hcon
      · cases hcon
      · cases hcon
  | _ => rw [hst] at h; cases h

private theorem b018_run_preserves (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      q.approved.Nodup →
      q.rejected.Nodup →
      (∀ k, k ∈ q.approved → k ∉ q.rejected) →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length) →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
          q = .ok p →
      p.approved.Nodup ∧ p.rejected.Nodup ∧
        (∀ k, k ∈ p.approved → k ∉ p.rejected) ∧
        (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts, p.status = .approved ts → ms.threshold ≤ p.approved.length) := by
  intro votes
  induction votes with
  | nil =>
      intro q p hndA hndR hdisj hvote hthr hrun
      cases hrun
      exact ⟨hndA, hndR, hdisj, hvote, hthr⟩
  | cons v vs ih =>
      intro q p hndA hndR hdisj hvote hthr hrun
      rw [List.foldlM_cons] at hrun
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                     else proposalReject ms q v.2.1 v.2.2) with
      | error e => rw [hstep] at hrun; cases hrun
      | ok q1 =>
          rw [hstep] at hrun
          obtain ⟨b, member, now⟩ := v
          cases b with
          | true =>
              have happ : proposalApprove ms q member now = .ok q1 := hstep
              obtain ⟨hndA1, hndR1, hdisj1⟩ :=
                proposalApprove_preserves_disjoint_and_nodup ms q q1 member now
                  hndA hndR hdisj happ
              have hvote1 : ∀ k ∈ q1.approved, ms.memberHasPermission k .vote = true := by
                intro k hk
                rw [b018_approve_approved_eq ms q q1 member now happ] at hk
                rw [mem_insertKeySorted] at hk
                cases hk with
                | inl hkm =>
                    rw [hkm]
                    exact (proposalApprove_requires_vote ms q q1 member now happ).2
                | inr hkq => exact hvote k hkq
              have hthr1 : ∀ ts, q1.status = .approved ts →
                  ms.threshold ≤ q1.approved.length := by
                intro ts hst
                exact proposalApprove_approved_implies_threshold ms q q1 member now ts
                  happ hst
              exact ih q1 p hndA1 hndR1 hdisj1 hvote1 hthr1 hrun
          | false =>
              have hrej : proposalReject ms q member now = .ok q1 := hstep
              obtain ⟨hndA1, hndR1, hdisj1⟩ :=
                proposalReject_preserves_disjoint_and_nodup ms q q1 member now
                  hndA hndR hdisj hrej
              have hvote1 : ∀ k ∈ q1.approved, ms.memberHasPermission k .vote = true := by
                intro k hk
                rw [b018_reject_approved_eq ms q q1 member now hrej] at hk
                exact hvote k (mem_removeKey_imp member k q.approved hk)
              have hthr1 : ∀ ts, q1.status = .approved ts →
                  ms.threshold ≤ q1.approved.length := by
                intro ts hst
                exact absurd hst (b018_reject_status_ne_approved ms q q1 member now hrej ts)
              exact ih q1 p hndA1 hndR1 hdisj1 hvote1 hthr1 hrun

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have h0 : p0.approved = [] ∧ p0.rejected = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hndA, -, -, hvote, hthr⟩ := b018_run_preserves ms votes p0 p
    (by rw [h0.1]; exact List.nodup_nil)
    (by rw [h0.2.1]; exact List.nodup_nil)
    (by rw [h0.1]; intro k hk; cases hk)
    (by rw [h0.1]; intro k hk; cases hk)
    (by rw [h0.2.2]; intro ts' hst; cases hst)
    hrun
  exact ⟨hndA, hvote, hthr ts happ⟩

import LeanGuard

open LeanGuard

private theorem bind_inv {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

private theorem map_inv {α β : Type} {x : Option α} {f : α → β} {b : β}
    (h : x.map f = some b) : ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none => simp at h
  | some a =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [decLE, List.length_cons, Nat.pow_succ']
    omega

private theorem encLE_decLE : ∀ (w : Nat) (k : Bytes), k.length = w → encLE w (decLE k) = k
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | w + 1, b :: bs, h => by
    have hbs : bs.length = w := by simpa using h
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [decLE, encLE, hmod, hdiv, encLE_decLE w bs hbs]
    congr 1
    simp

private theorem takeN_inv {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  by_cases hw : w ≤ bs.length
  · simp only [takeN, hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [List.length_take, hw], (List.take_append_drop w bs).symm⟩
  · simp [takeN, hw] at h

private theorem readLE_inv {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, hbs⟩ := takeN_inv ht
    refine ⟨?_, ?_⟩
    · have hlt := decLE_lt k
      rwa [hlen] at hlt
    · rw [hbs, encLE_decLE w k hlen]

private theorem done_inv {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    r = [] ∧ a = b := by
  by_cases hr : r = []
  · simp [done, hr] at h
    exact ⟨hr, h⟩
  · simp [done, hr] at h

private theorem decodeOptKey_inv {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨
      ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨⟨key, r'⟩, ht, hEq⟩ := map_inv h
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    obtain ⟨hlen, hbs⟩ := takeN_inv ht
    exact Or.inr ⟨key, rfl, hlen, by rw [hbs]⟩
  · cases h

private theorem system_canonical {d : Bytes} {op : Op} (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeSystem at h
  split at h
  · obtain ⟨⟨n, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨hn, hd⟩ := readLE_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    refine ⟨rfl, ?_, by rw [hd]; simp [encodeOp]⟩
    show n < 2 ^ 64
    omega
  · cases h

private theorem token_canonical {d : Bytes} {op : Op} (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeToken at h
  split at h
  · -- tokTransfer
    obtain ⟨⟨a, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨ha, hd⟩ := readLE_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    refine ⟨rfl, ?_, by rw [hd]; simp [encodeOp]⟩
    show a < 2 ^ 64
    omega
  · -- tokTransferChecked
    obtain ⟨⟨a, r1⟩, h1, h2⟩ := bind_inv h
    obtain ⟨⟨dc, r2⟩, h3, h4⟩ := bind_inv h2
    obtain ⟨ha, hd1⟩ := readLE_inv h1
    obtain ⟨hdc, hd2⟩ := readLE_inv h3
    obtain ⟨hr, rfl⟩ := done_inv h4
    subst hr
    refine ⟨rfl, ⟨by omega, by omega⟩, by rw [hd1, hd2]; simp [encodeOp]⟩
  · -- tokApprove
    obtain ⟨⟨a, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨ha, hd⟩ := readLE_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    refine ⟨rfl, ?_, by rw [hd]; simp [encodeOp]⟩
    show a < 2 ^ 64
    omega
  · -- tokApproveChecked
    obtain ⟨⟨a, r1⟩, h1, h2⟩ := bind_inv h
    obtain ⟨⟨dc, r2⟩, h3, h4⟩ := bind_inv h2
    obtain ⟨ha, hd1⟩ := readLE_inv h1
    obtain ⟨hdc, hd2⟩ := readLE_inv h3
    obtain ⟨hr, rfl⟩ := done_inv h4
    subst hr
    refine ⟨rfl, ⟨by omega, by omega⟩, by rw [hd1, hd2]; simp [encodeOp]⟩
  · -- tokSetAuthority
    obtain ⟨⟨t, r1⟩, h1, h2⟩ := bind_inv h
    obtain ⟨⟨k, r2⟩, h3, h4⟩ := bind_inv h2
    obtain ⟨ht, hd1⟩ := readLE_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h4
    subst hr
    rcases decodeOptKey_inv h3 with ⟨rfl, hd2⟩ | ⟨key, rfl, hkey, hd2⟩
    · refine ⟨rfl, ⟨by omega, by simp⟩, by rw [hd1, hd2]; simp [encodeOp]⟩
    · refine ⟨rfl, ⟨by omega, ?_⟩, by rw [hd1, hd2]; simp [encodeOp]⟩
      intro key' hEq
      simp only [Option.some.injEq] at hEq
      rw [← hEq]
      exact hkey
  · -- tokClose
    obtain ⟨hr, rfl⟩ := done_inv h
    subst hr
    exact ⟨rfl, trivial, rfl⟩
  · -- tokBurn
    obtain ⟨⟨a, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨ha, hd⟩ := readLE_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    refine ⟨rfl, ?_, by rw [hd]; simp [encodeOp]⟩
    show a < 2 ^ 64
    omega
  · -- tokBurnChecked
    obtain ⟨⟨a, r1⟩, h1, h2⟩ := bind_inv h
    obtain ⟨⟨dc, r2⟩, h3, h4⟩ := bind_inv h2
    obtain ⟨ha, hd1⟩ := readLE_inv h1
    obtain ⟨hdc, hd2⟩ := readLE_inv h3
    obtain ⟨hr, rfl⟩ := done_inv h4
    subst hr
    refine ⟨rfl, ⟨by omega, by omega⟩, by rw [hd1, hd2]; simp [encodeOp]⟩
  · cases h

private theorem computeBudget_canonical {d : Bytes} {op : Op}
    (h : decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeComputeBudget at h
  split at h
  · obtain ⟨⟨u, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨hu, hd⟩ := readLE_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    refine ⟨rfl, ?_, by rw [hd]; simp [encodeOp]⟩
    show u < 2 ^ 32
    omega
  · obtain ⟨⟨p, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨hp, hd⟩ := readLE_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    refine ⟨rfl, ?_, by rw [hd]; simp [encodeOp]⟩
    show p < 2 ^ 64
    omega
  · cases h

private theorem ata_canonical {d : Bytes} {op : Op} (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeAta at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  · cases h

private theorem esc_canonical {d : Bytes} {e : EscOp} (h : decodeEsc d = some e) :
    (Op.esc e).WellFormed ∧ encodeOp (Op.esc e) = d := by
  unfold decodeEsc at h
  split at h
  · -- openEscrow
    obtain ⟨⟨a, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨hlen, hd⟩ := takeN_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    exact ⟨hlen, by rw [hd]; simp [encodeOp]⟩
  · -- commit
    obtain ⟨⟨hash, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨hlen, hd⟩ := takeN_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    exact ⟨hlen, by rw [hd]; simp [encodeOp]⟩
  · -- release
    obtain ⟨⟨ph, r1⟩, h1, h2⟩ := bind_inv h
    obtain ⟨⟨pay, r2⟩, h3, h4⟩ := bind_inv h2
    obtain ⟨⟨salt, r3⟩, h5, h6⟩ := bind_inv h4
    obtain ⟨⟨n, r4⟩, h7, h8⟩ := bind_inv h6
    obtain ⟨⟨proof, r5⟩, h9, h10⟩ := bind_inv h8
    obtain ⟨⟨pv, r6⟩, h11, h12⟩ := bind_inv h10
    obtain ⟨hph, hd1⟩ := takeN_inv h1
    obtain ⟨hpay, hd2⟩ := takeN_inv h3
    obtain ⟨hsalt, hd3⟩ := takeN_inv h5
    obtain ⟨hn, hd4⟩ := readLE_inv h7
    obtain ⟨hproof, hd5⟩ := takeN_inv h9
    obtain ⟨hpv, hd6⟩ := takeN_inv h11
    obtain ⟨hr, rfl⟩ := done_inv h12
    subst hr
    refine ⟨⟨hph, hpay, hsalt, by omega, hpv⟩, ?_⟩
    rw [hd1, hd2, hd3, hd4, hd5, hd6]
    simp [encodeOp, hproof]
  · -- withdraw
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  · -- closeCommitment
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  · -- rotateAttestor
    obtain ⟨⟨key, r'⟩, h1, h2⟩ := bind_inv h
    obtain ⟨hlen, hd⟩ := takeN_inv h1
    obtain ⟨hr, rfl⟩ := done_inv h2
    subst hr
    simp only [List.append_nil] at hd
    exact ⟨hlen, by rw [hd]; simp [encodeOp]⟩
  · cases h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact system_canonical h
  | token => exact token_canonical h
  | computeBudget => exact computeBudget_canonical h
  | escrow =>
    obtain ⟨e, he, rfl⟩ := map_inv h
    obtain ⟨hwf, henc⟩ := esc_canonical he
    exact ⟨rfl, hwf, henc⟩
  | ata => exact ata_canonical h
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩

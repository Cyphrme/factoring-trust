-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The two theorems check by kernel evaluation that every claim's
grade is `Evidence.classify`'s verdict on it, under the
instantiation of `Evidence.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
-/

namespace Evidence.SelfInstance

open Evidence.Grades

/-- The paper's claims in the guide's order: obligation id and grade. -/
def claims : List (String × Grade) := [
  ("abstract-engage", .given),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .given),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .anonymous),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .given),  -- n
  ("intro-engage", .given),  -- o
  ("intro-setting", .given),  -- p
  ("intro-grants", .given),  -- q
  ("intro-thesis", .mechanized),  -- r
  ("intro-axes", .given),  -- s
  ("intro-provenance-frame", .given),  -- t
  ("intro-cells", .mechanized),  -- u
  ("intro-purpose", .given),  -- v
  ("intro-theorem-named", .mechanized),  -- w
  ("intro-instances-named", .mechanized),  -- x
  ("intro-the-line", .anonymous),  -- y
  ("intro-industry", .anonymous),  -- z
  ("intro-discipline-stated", .given),  -- aa
  ("intro-lifting", .anonymous),  -- ab
  ("intro-contributions", .anonymous),  -- ac
  ("intro-lifting", .mechanized),  -- ad
  ("intro-engine-status", .anonymous),  -- ae
  ("intro-contributions", .anonymous),  -- af
  ("intro-contributions", .anonymous),  -- ag
  ("asm-grants", .given),  -- ah
  ("asm-grant-one", .mechanized),  -- ai
  ("asm-deployed", .vouched),  -- aj
  ("asm-grant-two", .reasoned),  -- ak
  ("asm-count", .mechanized),  -- al
  ("asm-adversary", .given),  -- am
  ("asm-bounds", .given),  -- an
  ("model-engage", .given),  -- ao
  ("model-thread", .mechanized),  -- ap
  ("model-forced", .mechanized),  -- aq
  ("model-free", .reasoned),  -- ar
  ("char-engage", .given),  -- as
  ("char-legs", .mechanized),  -- at
  ("char-cap", .reasoned),  -- au
  ("char-write-once", .mechanized),  -- av
  ("char-main", .mechanized),  -- aw
  ("char-noncrossing", .mechanized),  -- ax
  ("char-representation", .mechanized),  -- ay
  ("char-owners", .mechanized),  -- az
  ("char-uniqueness", .mechanized),  -- ba
  ("char-rank", .mechanized),  -- bb
  ("char-cube", .mechanized),  -- bc
  ("char-complete", .mechanized),  -- bd
  ("char-three", .reasoned),  -- be
  ("char-error", .reasoned),  -- bf
  ("asm-pullback", .mechanized),  -- bg
  ("asm-pullback-reading", .reasoned),  -- bh
  ("char-limits", .mechanized),  -- bi
  ("asm-priced", .reasoned),  -- bj
  ("char-prior", .vouched),  -- bk
  ("rep-engage", .mechanized),  -- bl
  ("rep-faces", .mechanized),  -- bm
  ("rep-rice", .vouched),  -- bn
  ("rep-eon", .vouched),  -- bo
  ("rep-repair", .mechanized),  -- bp
  ("rep-exit-rule", .reasoned),  -- bq
  ("rep-exits", .vouched),  -- br
  ("rep-representation", .mechanized),  -- bs
  ("rep-asymmetry", .mechanized),  -- bt
  ("rep-open", .mechanized),  -- bu
  ("log-engage", .given),  -- bv
  ("log-normal-form", .mechanized),  -- bw
  ("log-structure", .mechanized),  -- bx
  ("log-erasure", .mechanized),  -- by
  ("log-independent", .reasoned),  -- bz
  ("log-width", .mechanized),  -- ca
  ("log-width-not-fold", .vouched),  -- cb
  ("log-boundary", .mechanized),  -- cc
  ("log-eusynoptic", .mechanized),  -- cd
  ("log-engine", .anonymous),  -- ce
  ("log-key-expiry", .mechanized),  -- cf
  ("log-handoff", .given),  -- cg
  ("related-work-engage", .given),  -- ch
  ("rw-question-not-posed", .anonymous),  -- ci
  ("rw-by-coordinate", .anonymous),  -- cj
  ("rw-concession", .anonymous),  -- ck
  ("rw-concession", .reasoned),  -- cl
  ("rw-trust-literatures", .anonymous),  -- cm
  ("rw-near-compositions", .anonymous),  -- cn
  ("rw-near-compositions", .mechanized),  -- co
  ("rw-lifting", .anonymous),  -- cp
  ("rw-lifting", .mechanized),  -- cq
  ("field-engage", .given),  -- cr
  ("field-table", .anonymous),  -- cs
  ("field-nix", .anonymous),  -- ct
  ("field-nix", .reasoned),  -- cu
  ("field-table", .anonymous),  -- cv
  ("field-table", .reasoned),  -- cw
  ("scope-guard", .mechanized),  -- cx
  ("scope-guard", .reasoned),  -- cy
  ("scope-guard", .anonymous),  -- cz
  ("scope-engage", .given),  -- da
  ("scope-guard", .anonymous),  -- db
  ("scope-guard", .reasoned),  -- dc
  ("scope-guard", .reasoned),  -- dd
  ("scope-guard", .given),  -- de
  ("scope-one-message", .anonymous),  -- df
  ("scope-no-prover", .reasoned),  -- dg
  ("scope-polynomial-stratum", .reasoned),  -- dh
  ("scope-polynomial-stratum", .mechanized),  -- di
  ("scope-binding", .mechanized),  -- dj
  ("scope-representation-reading", .mechanized),  -- dk
  ("scope-classifies-nothing", .anonymous),  -- dl
  ("scope-commitment-source", .reasoned),  -- dm
  ("scope-commitment-source", .mechanized),  -- dn
  ("scope-commitment-source", .reasoned),  -- do
  ("scope-commitment-source", .anonymous),  -- dp
  ("scope-one-vouch", .mechanized),  -- dq
  ("scope-out", .given),  -- dr
  ("future-work-engage", .given),  -- ds
  ("fw-tree-records", .reasoned),  -- dt
  ("fw-tree-records", .given),  -- du
  ("fw-crypto", .mechanized),  -- dv
  ("fw-crypto", .given),  -- dw
  ("fw-crypto", .anonymous),  -- dx
  ("fw-distsys", .reasoned),  -- dy
  ("fw-distsys", .given),  -- dz
  ("fw-distsys", .anonymous),  -- ea
  ("fw-db-kr", .anonymous),  -- eb
  ("fw-epistemic", .anonymous),  -- ec
  ("fw-lifting", .mechanized),  -- ed
  ("fw-lifting", .given),  -- ee
  ("fw-growth-model", .anonymous),  -- ef
  ("fw-security", .given),  -- eg
  ("fw-engine", .anonymous),  -- eh
  ("fw-law", .anonymous),  -- ei
  ("fw-companions", .given),  -- ej
  ("conclusion-engage", .mechanized),  -- ek
  ("conclusion-engage", .given),  -- el
  ("concl-the-line-closed", .given),  -- em
  ("ack-write", .given),  -- en
  ("ack-write", .anonymous)  -- eo
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones
    unestablished, vouched and reasoned ones vouched, mechanized ones
    closed. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned claims
    are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

end Evidence.SelfInstance

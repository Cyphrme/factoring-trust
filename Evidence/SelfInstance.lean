-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

**Rank: structures (3), the evidence record; a domain reading.** It reads
the instantiation of `Evidence.Grades` and contributes its two kernel
checks, the claim table being generated.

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
  ("model-engage", .given),  -- ah
  ("model-record", .mechanized),  -- ai
  ("model-strata", .mechanized),  -- aj
  ("model-data-complexity", .given),  -- ak
  ("model-claim-determined", .mechanized),  -- al
  ("model-monotone", .mechanized),  -- am
  ("model-commitment-scheme", .mechanized),  -- an
  ("model-floor", .mechanized),  -- ao
  ("model-floor", .given),  -- ap
  ("model-floor", .mechanized),  -- aq
  ("model-coinages", .given),  -- ar
  ("model-etymology", .anonymous),  -- as
  ("model-branching", .mechanized),  -- at
  ("model-closure", .mechanized),  -- au
  ("model-closure", .mechanized),  -- av
  ("model-two-orders", .mechanized),  -- aw
  ("grammar-engage", .given),  -- ax
  ("gram-ranges", .anonymous),  -- ay
  ("gram-forms", .mechanized),  -- az
  ("gram-strata", .mechanized),  -- ba
  ("gram-fstar", .anonymous),  -- bb
  ("gram-two-calculi", .mechanized),  -- bc
  ("gram-terms", .anonymous),  -- bd
  ("gram-sentences", .mechanized),  -- be
  ("gram-law-persistence", .mechanized),  -- bf
  ("gram-law-surface", .mechanized),  -- bg
  ("gram-law-basis", .mechanized),  -- bh
  ("gram-f1-guard", .mechanized),  -- bi
  ("gram-refutation", .reasoned),  -- bj
  ("gram-healing", .mechanized),  -- bk
  ("gram-design-dial", .reasoned),  -- bl
  ("gram-eligibility", .reasoned),  -- bm
  ("gram-eligibility", .anonymous),  -- bn
  ("gram-eligibility", .anonymous),  -- bo
  ("gram-key-expiry", .mechanized),  -- bp
  ("gram-composition", .anonymous),  -- bq
  ("gram-composition", .mechanized),  -- br
  ("gram-adequacy-claim", .anonymous),  -- bs
  ("gram-adequacy-claim", .anonymous),  -- bt
  ("gram-adequacy-claim", .anonymous),  -- bu
  ("gram-interval", .reasoned),  -- bv
  ("gram-interval", .mechanized),  -- bw
  ("gram-line", .anonymous),  -- bx
  ("trichotomy-engage", .given),  -- by
  ("tri-snap", .mechanized),  -- bz
  ("tri-snap", .mechanized),  -- ca
  ("tri-end", .mechanized),  -- cb
  ("tri-strata", .mechanized),  -- cc
  ("tri-gates", .mechanized),  -- cd
  ("tri-closure", .mechanized),  -- ce
  ("tri-arity", .anonymous),  -- cf
  ("tri-adequacy", .anonymous),  -- cg
  ("tri-adequacy", .anonymous),  -- ch
  ("tri-adequacy", .anonymous),  -- ci
  ("tri-adequacy", .anonymous),  -- cj
  ("corollaries-engage", .given),  -- ck
  ("cor-eon", .mechanized),  -- cl
  ("cor-eon", .mechanized),  -- cm
  ("cor-eon", .anonymous),  -- cn
  ("cor-ealm", .mechanized),  -- co
  ("cor-calm-cap", .mechanized),  -- cp
  ("cor-calm-cap", .reasoned),  -- cq
  ("cor-calm-cap", .anonymous),  -- cr
  ("cor-restriction", .mechanized),  -- cs
  ("cor-break", .mechanized),  -- ct
  ("cor-eusynopsis-not-axis", .mechanized),  -- cu
  ("cor-eusynopsis-not-axis", .reasoned),  -- cv
  ("cor-forced-minimal", .reasoned),  -- cw
  ("cor-laws-proved", .mechanized),  -- cx
  ("cor-lifting", .mechanized),  -- cy
  ("instances-engage", .given),  -- cz
  ("inst-class-named", .anonymous),  -- da
  ("inst-class-named", .mechanized),  -- db
  ("inst-class", .given),  -- dc
  ("inst-class", .mechanized),  -- dd
  ("inst-class", .anonymous),  -- de
  ("inst-class", .anonymous),  -- df
  ("inst-axes", .mechanized),  -- dg
  ("inst-constructed", .mechanized),  -- dh
  ("inst-bound", .reasoned),  -- di
  ("inst-bound", .mechanized),  -- dj
  ("inst-bound", .anonymous),  -- dk
  ("inst-consistency", .anonymous),  -- dl
  ("inst-scale", .anonymous),  -- dm
  ("inst-currency", .reasoned),  -- dn
  ("inst-currency", .mechanized),  -- do
  ("inst-currency", .anonymous),  -- dp
  ("inst-why-eusynoptic-proofs", .reasoned),  -- dq
  ("inst-ads-line", .anonymous),  -- dr
  ("inst-practical-natural", .anonymous),  -- ds
  ("inst-identity", .mechanized),  -- dt
  ("inst-identity", .anonymous),  -- du
  ("inst-identity-residue", .reasoned),  -- dv
  ("inst-identity-joint", .mechanized),  -- dw
  ("inst-surety", .mechanized),  -- dx
  ("inst-ceiling-nesting", .mechanized),  -- dy
  ("inst-ceiling-objective", .reasoned),  -- dz
  ("self-instance-guard", .given),  -- ea
  ("self-instance-classify", .reasoned),  -- eb
  ("self-instance-basis", .mechanized),  -- ec
  ("self-instance-classify", .reasoned),  -- ed
  ("related-work-engage", .given),  -- ee
  ("rw-question-not-posed", .anonymous),  -- ef
  ("rw-by-coordinate", .anonymous),  -- eg
  ("rw-concession", .anonymous),  -- eh
  ("rw-concession", .reasoned),  -- ei
  ("rw-trust-literatures", .anonymous),  -- ej
  ("rw-near-compositions", .anonymous),  -- ek
  ("rw-near-compositions", .mechanized),  -- el
  ("rw-lifting", .anonymous),  -- em
  ("rw-lifting", .mechanized),  -- en
  ("field-engage", .given),  -- eo
  ("field-table", .anonymous),  -- ep
  ("field-nix", .anonymous),  -- eq
  ("field-nix", .reasoned),  -- er
  ("field-table", .anonymous),  -- es
  ("field-table", .reasoned),  -- et
  ("scope-guard", .mechanized),  -- eu
  ("scope-guard", .reasoned),  -- ev
  ("scope-guard", .anonymous),  -- ew
  ("scope-engage", .given),  -- ex
  ("scope-guard", .anonymous),  -- ey
  ("scope-guard", .reasoned),  -- ez
  ("scope-guard", .reasoned),  -- fa
  ("scope-guard", .given),  -- fb
  ("scope-one-message", .anonymous),  -- fc
  ("scope-no-prover", .reasoned),  -- fd
  ("scope-polynomial-stratum", .reasoned),  -- fe
  ("scope-polynomial-stratum", .mechanized),  -- ff
  ("scope-binding", .mechanized),  -- fg
  ("scope-representation-reading", .mechanized),  -- fh
  ("scope-classifies-nothing", .anonymous),  -- fi
  ("scope-commitment-source", .reasoned),  -- fj
  ("scope-commitment-source", .mechanized),  -- fk
  ("scope-commitment-source", .reasoned),  -- fl
  ("scope-commitment-source", .anonymous),  -- fm
  ("scope-one-vouch", .mechanized),  -- fn
  ("scope-out", .given),  -- fo
  ("future-work-engage", .given),  -- fp
  ("fw-tree-records", .reasoned),  -- fq
  ("fw-tree-records", .given),  -- fr
  ("fw-crypto", .mechanized),  -- fs
  ("fw-crypto", .given),  -- ft
  ("fw-crypto", .anonymous),  -- fu
  ("fw-distsys", .reasoned),  -- fv
  ("fw-distsys", .given),  -- fw
  ("fw-distsys", .anonymous),  -- fx
  ("fw-db-kr", .anonymous),  -- fy
  ("fw-epistemic", .anonymous),  -- fz
  ("fw-lifting", .mechanized),  -- ga
  ("fw-lifting", .given),  -- gb
  ("fw-growth-model", .anonymous),  -- gc
  ("fw-security", .given),  -- gd
  ("fw-engine", .anonymous),  -- ge
  ("fw-law", .anonymous),  -- gf
  ("fw-companions", .given),  -- gg
  ("conclusion-engage", .mechanized),  -- gh
  ("conclusion-engage", .given),  -- gi
  ("concl-the-line-closed", .given),  -- gj
  ("ack-write", .given),  -- gk
  ("ack-write", .anonymous)  -- gl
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

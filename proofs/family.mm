${
  $d l A $.
  $d l B $.
  $d l F $.
  $d d A $.
  $d d B $.
  $d d F $.
  $d l d $.
  rmfam.def $e |- C = { d e. ( B ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC _D
    d ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A
    ) ) ) } $.
  $( A normalized map in this family has a holomorphic left inverse defined on
    the whole target. No image or inverse domain is presumed equal to the
    disk. $)
  rmfamel $p |- ( F e. C <-> ( F e. ( B ^m A ) /\ ( ( F ` 0 ) = 0 /\ A C_ dom
    ( CC _D F ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. F ) = (
    _I |` A ) ) ) ) ) $=
    cc0 vd cv cfv cc0 wceq cA cc vd cv cdv co cdm wss cB cc vl cv cdv co cdm
      wss vl cv vd cv ccom cid cA cres wceq wa vl cB cB cmap co wrex w3a cc0
      cF cfv cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv cdv co cdm wss vl cv
      cF ccom cid cA cres wceq wa vl cB cB cmap co wrex w3a vd cF cB cA cmap
      co cC vd cv cF wceq cc0 vd cv cfv cc0 wceq cc0 cF cfv cc0 wceq cA cc vd
      cv cdv co cdm wss cA cc cF cdv co cdm wss cB cc vl cv cdv co cdm wss vl
      cv vd cv ccom cid cA cres wceq wa vl cB cB cmap co wrex cB cc vl cv cdv
      co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB cB cmap co wrex vd cv
      cF wceq cc0 vd cv cfv cc0 cF cfv cc0 vd cv cF wceq cc0 vd cv cF vd cv cF
      wceq id fveq1d eqeq1d vd cv cF wceq cc vd cv cdv co cdm cc cF cdv co cdm
      cA vd cv cF wceq cc vd cv cdv co cc cF cdv co vd cv cF wceq vd cv cF cc
      cdv vd cv cF wceq id oveq2d dmeqd sseq2d vd cv cF wceq cB cc vl cv cdv
      co cdm wss vl cv vd cv ccom cid cA cres wceq wa cB cc vl cv cdv co cdm
      wss vl cv cF ccom cid cA cres wceq wa vl cB cB cmap co vd cv cF wceq vl
      cv vd cv ccom cid cA cres wceq vl cv cF ccom cid cA cres wceq cB cc vl
      cv cdv co cdm wss vd cv cF wceq vl cv vd cv ccom vl cv cF ccom cid cA
      cres vd cv cF vl cv coeq2 eqeq1d anbi2d rexbidv 3anbi123d rmfam.def
      elrab2 $.
  rmfam.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmfam.ob $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  $( Set membership stated with an ordinary function judgement. $)
  rmfamiff $p |- ( ph -> ( F e. C <-> ( F : A --> B /\ ( ( F ` 0 ) = 0 /\ A C_
    dom ( CC _D F ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. F )
    = ( _I |` A ) ) ) ) ) ) $=
    wph cF cC wcel cF cB cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co
      cdm wss cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl
      cB cB cmap co wrex w3a wa cA cB cF wf cc0 cF cfv cc0 wceq cA cc cF cdv
      co cdm wss cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa
      vl cB cB cmap co wrex w3a wa cF cC wcel cF cB cA cmap co wcel cc0 cF cfv
      cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv cdv co cdm wss vl cv cF
      ccom cid cA cres wceq wa vl cB cB cmap co wrex w3a wa wb wph cA cB cC cF
      vd vl rmfam.def rmfamel a1i wph cF cB cA cmap co wcel cA cB cF wf cc0 cF
      cfv cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv cdv co cdm wss vl cv cF
      ccom cid cA cres wceq wa vl cB cB cmap co wrex w3a wph cB cA cF ccnfld
      ctopn cfv ccnfld ctopn cfv rmfam.ob rmfam.oa elmapd anbi1d bitrd $.
$}

${
  $d d A $.
  $d d B $.
  $d d F $.
  $d l A $.
  $d l B $.
  $d l F $.
  $d d l $.
  rmcand.def $e |- C = { d e. ( B ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC _D
    d ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A
    ) ) ) } $.
  rmcand.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmcand.ob $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmcand.mem $e |- ( ph -> F e. C ) $.
  rmcandf $p |- ( ph -> F : A --> B ) $=
    wph cA cB cF wf cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv
      cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB cB cmap co wrex
      w3a wph cF cC wcel cA cB cF wf cc0 cF cfv cc0 wceq cA cc cF cdv co cdm
      wss cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB
      cB cmap co wrex w3a wa rmcand.mem wph cA cB cC cF vd vl rmcand.def
      rmcand.oa rmcand.ob rmfamiff mpbid simpld $.
  rmcandprop $p |- ( ph -> ( ( F ` 0 ) = 0 /\ A C_ dom ( CC _D F ) /\ E. l e.
    ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. F ) = ( _I |` A ) ) ) ) $=
    wph cA cB cF wf cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv
      cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB cB cmap co wrex
      w3a wph cF cC wcel cA cB cF wf cc0 cF cfv cc0 wceq cA cc cF cdv co cdm
      wss cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB
      cB cmap co wrex w3a wa rmcand.mem wph cA cB cC cF vd vl rmcand.def
      rmcand.oa rmcand.ob rmfamiff mpbid simprd $.
  $( Normalized at zero. $)
  rmcand0 $p |- ( ph -> ( F ` 0 ) = 0 ) $=
    wph cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv cdv co cdm wss
      vl cv cF ccom cid cA cres wceq wa vl cB cB cmap co wrex wph cA cB cC cF
      vd vl rmcand.def rmcand.oa rmcand.ob rmcand.mem rmcandprop simp1d $.
  $( Complex differentiability of the candidate. $)
  rmcandhol $p |- ( ph -> A C_ dom ( CC _D F ) ) $=
    wph cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv cdv co cdm wss
      vl cv cF ccom cid cA cres wceq wa vl cB cB cmap co wrex wph cA cB cC cF
      vd vl rmcand.def rmcand.oa rmcand.ob rmcand.mem rmcandprop simp2d $.
  $( Existence of an extension of its left inverse. $)
  rmcandleft $p |- ( ph -> E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o.
    F ) = ( _I |` A ) ) ) $=
    wph cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss cB cc vl cv cdv co cdm wss
      vl cv cF ccom cid cA cres wceq wa vl cB cB cmap co wrex wph cA cB cC cF
      vd vl rmcand.def rmcand.oa rmcand.ob rmcand.mem rmcandprop simp3d $.
$}

${
  $d l A $.
  $d l B $.
  $d l F $.
  $d l G $.
  $d d A $.
  $d d B $.
  $d d F $.
  $d d G $.
  $d l d $.
  rmnew.def $e |- C = { d e. ( B ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC _D
    d ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A
    ) ) ) } $.
  rmnew.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmnew.ob $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmnew.f $e |- ( ph -> F : A --> B ) $.
  rmnew.z $e |- ( ph -> ( F ` 0 ) = 0 ) $.
  rmnew.hol $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmnew.g $e |- ( ph -> G : B --> B ) $.
  rmnew.ghol $e |- ( ph -> B C_ dom ( CC _D G ) ) $.
  rmnew.left $e |- ( ph -> ( G o. F ) = ( _I |` A ) ) $.
  $( Admit an explicit normalized map and holomorphic left inverse into the
    family. $)
  rmnew $p |- ( ph -> F e. C ) $=
    wph cF cC wcel cA cB cF wf cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss cB
      cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB cB cmap
      co wrex w3a wa wph cA cB cF wf cc0 cF cfv cc0 wceq cA cc cF cdv co cdm
      wss cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB
      cB cmap co wrex w3a rmnew.f wph cc0 cF cfv cc0 wceq cA cc cF cdv co cdm
      wss cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa vl cB
      cB cmap co wrex rmnew.z rmnew.hol wph cB cc vl cv cdv co cdm wss vl cv
      cF ccom cid cA cres wceq wa cB cc cG cdv co cdm wss cG cF ccom cid cA
      cres wceq wa vl cG cB cB cmap co vl cv cG wceq cB cc vl cv cdv co cdm
      wss cB cc cG cdv co cdm wss vl cv cF ccom cid cA cres wceq cG cF ccom
      cid cA cres wceq vl cv cG wceq cc vl cv cdv co cdm cc cG cdv co cdm cB
      vl cv cG wceq cc vl cv cdv co cc cG cdv co vl cv cG wceq vl cv cG cc cdv
      vl cv cG wceq id oveq2d dmeqd sseq2d vl cv cG wceq vl cv cF ccom cG cF
      ccom cid cA cres vl cv cG cF coeq1 eqeq1d anbi12d wph cB cB cG ccnfld
      ctopn cfv ccnfld ctopn cfv rmnew.ob rmnew.ob rmnew.g elmapdd wph cB cc
      cG cdv co cdm wss cG cF ccom cid cA cres wceq rmnew.ghol rmnew.left jca
      rspcedvdw 3jca jca wph cA cB cC cF vd vl rmnew.def rmnew.oa rmnew.ob
      rmfamiff mpbird $.
$}

${
  $d l A $.
  $d l B $.
  $d d A $.
  $d d B $.
  $d l d $.
  rmseed.def $e |- C = { d e. ( B ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC _D
    d ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A
    ) ) ) } $.
  rmseed.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmseed.ob $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmseed.sub $e |- ( ph -> A C_ B ) $.
  rmseed.z $e |- ( ph -> 0 e. A ) $.
  $( The identity embedding of the bounded source is an actual seed. Its left
    inverse extends to the identity on the full disk. $)
  rmseed $p |- ( ph -> ( _I |` A ) e. C ) $=
    wph cA cB cC cid cA cres cid cB cres vd vl rmseed.def rmseed.oa rmseed.ob
      wph cA cA cid cA cres wf cA cB wss cA cB cid cA cres wf cA cA cid cA
      cres wf wph cA cA cid cA cres wf1o cA cA cid cA cres wf cA f1oi cA cA
      cid cA cres f1of ax-mp a1i rmseed.sub cA cA cB cid cA cres fss syl2anc
      wph cc0 cA wcel cc0 cid cA cres cfv cc0 wceq rmseed.z cA cc0 fvresi syl
      wph cA ccnfld ctopn cfv wcel cA cc cid cA cres cdv co cdm wss rmseed.oa
      cA rmhol syl cB cB cid cB cres wf wph cB cB cid cB cres wf1o cB cB cid
      cB cres wf cB f1oi cB cB cid cB cres f1of ax-mp a1i wph cB ccnfld ctopn
      cfv wcel cB cc cid cB cres cdv co cdm wss rmseed.ob cB rmhol syl wph cA
      cB cid cA cres wf cid cB cres cid cA cres ccom cid cA cres wceq wph cA
      cA cid cA cres wf cA cB wss cA cB cid cA cres wf cA cA cid cA cres wf
      wph cA cA cid cA cres wf1o cA cA cid cA cres wf cA f1oi cA cA cid cA
      cres f1of ax-mp a1i rmseed.sub cA cA cB cid cA cres fss syl2anc cA cB
      cid cA cres fcoi2 syl rmnew $.
$}

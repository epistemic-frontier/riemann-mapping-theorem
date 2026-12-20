  $( The complex open unit ball is open for the topology of the complex field.
    $)
  rmdkbop $p |- ( 0 ( ball ` ( abs o. - ) ) 1 ) e. ( TopOpen ` CCfld ) $=
    cabs cmin ccom cc cxmet cfv wcel cc0 cc wcel c1 cxr wcel cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel cnxmet 0cn 1xr cabs cmin ccom cc0
      c1 ccnfld ctopn cfv cc ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopn
      blopn mp3an $.
  rmdkbss $p |- ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ CC $=
    cabs cmin ccom cc cxmet cfv wcel cc0 cc wcel c1 cxr wcel cc0 c1 cabs cmin
      ccom cbl cfv co cc wss cnxmet 0cn 1xr cabs cmin ccom cc0 c1 cc blssm
      mp3an $.
  $( Membership in the open unit ball includes the complex-number condition.
    $)
  rmdkbel $p |- ( Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) <-> ( Z e. CC /\ ( abs
    ` Z ) < 1 ) ) $=
    cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cc0 c1 cabs cmin
      ccom cbl cfv co wcel wa cZ cc wcel cZ cabs cfv c1 clt wbr wa cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel cZ cc wcel cc0 c1 cabs cmin ccom cbl cfv
      co cc cZ rmdkbss sseli pm4.71ri cZ cc wcel cZ cc0 c1 cabs cmin ccom cbl
      cfv co wcel cZ cabs cfv c1 clt wbr cZ cc wcel cZ cc0 c1 cabs cmin ccom
      cbl cfv co wcel cZ cc0 cabs cmin ccom co c1 clt wbr cZ cabs cfv c1 clt
      wbr cc0 cc wcel cZ cc wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ
      cc0 cabs cmin ccom co c1 clt wbr wb 0cn cabs cmin ccom cc cxmet cfv wcel
      c1 cxr wcel wa cc0 cc wcel cZ cc wcel wa cZ cc0 c1 cabs cmin ccom cbl
      cfv co wcel cZ cc0 cabs cmin ccom co c1 clt wbr wb cabs cmin ccom cc
      cxmet cfv wcel c1 cxr wcel cnxmet 1xr pm3.2i cZ cabs cmin ccom cc0 c1 cc
      elbl3 mpan mpan cZ cc wcel cZ cc0 cabs cmin ccom co cZ cabs cfv c1 clt
      cZ cc wcel cZ cc0 cabs cmin ccom co cZ cc0 cmin co cabs cfv cZ cabs cfv
      cZ cc wcel cc0 cc wcel cZ cc0 cabs cmin ccom co cZ cc0 cmin co cabs cfv
      wceq 0cn cZ cc0 cabs cmin ccom cabs cmin ccom eqid cnmetdval mpan2 cZ cc
      wcel cZ cc0 cmin co cZ cabs cZ subid1 fveq2d eqtrd breq1d bitrd pm5.32i
      bitri $.
  rmdkb0 $p |- 0 e. ( 0 ( ball ` ( abs o. - ) ) 1 ) $=
    cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel cc0 cc wcel cc0 cabs cfv c1 clt
      wbr wa cc0 cc wcel cc0 cabs cfv c1 clt wbr 0cn cc0 cabs cfv c1 clt wbr
      cc0 c1 clt wbr 0lt1 cc0 cabs cfv cc0 c1 clt abs0 breq1i mpbir pm3.2i cc0
      rmdkbel mpbir $.
${
  $( Shared derivation using fveq2d, id. $)
  rmfsx038 $p |- ( x = A -> ( B ` x ) = ( B ` A ) ) $=
    vx cv cA wceq vx cv cA cB vx cv cA wceq id fveq2d $.
$}

${
  rmfsx095.1 $e |- ( ph -> A = C ) $.
  $( Shared derivation using breq1d, fveq2d. $)
  rmfsx095 $p |- ( ph -> ( ( B ` A ) D .|| <-> ( B ` C ) D .|| ) ) $=
    wph cA cB cfv cC cB cfv c.pa cD wph cA cC cB rmfsx095.1 fveq2d breq1d $.
$}

${
  $d z Z $.
  $( Membership in the modulus presentation of the unit disk. $)
  rmdkel $p |- ( Z e. { z e. CC | ( abs ` z ) < 1 } <-> ( Z e. CC /\ ( abs ` Z
    ) < 1 ) ) $=
    vz cv cabs cfv c1 clt wbr cZ cabs cfv c1 clt wbr vz cZ cc vz cv cZ wceq vz
      cv cabs cZ c1 clt vz cv cZ wceq id rmfsx095 elrab $.
$}

${
  $d x z $.
  $( The two presentations of the unit disk agree. $)
  rmdkeq $p |- { z e. CC | ( abs ` z ) < 1 } = ( 0 ( ball ` ( abs o. - ) ) 1 )
    $=
    vx vz cv cabs cfv c1 clt wbr vz cc crab cc0 c1 cabs cmin ccom cbl cfv co
      vx cv vz cv cabs cfv c1 clt wbr vz cc crab wcel vx cv cc wcel vx cv cabs
      cfv c1 clt wbr wa vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vz vx cv
      rmdkel vx cv rmdkbel bitr4i eqriv $.
$}

  rmdkop $p |- { z e. CC | ( abs ` z ) < 1 } e. ( TopOpen ` CCfld ) $=
    vz cv cabs cfv c1 clt wbr vz cc crab cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv vz rmdkeq rmdkbop eqeltri $.
  rmdk0 $p |- 0 e. { z e. CC | ( abs ` z ) < 1 } $=
    cc0 cc0 c1 cabs cmin ccom cbl cfv co vz cv cabs cfv c1 clt wbr vz cc crab
      rmdkb0 vz rmdkeq eleqtrri $.

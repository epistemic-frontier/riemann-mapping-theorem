${
  $d z U $.
  $d z L $.
  rmschclosed.1 $e |- ( ph -> U e. CC ) $.
  rmschclosed.2 $e |- ( ph -> L e. RR ) $.
  rmschclosed.3 $e |- ( ph -> 1 < L ) $.
  $( Each individual closed disk is closed in the usual complex topology. $)
  rmschclosed $p |- ( ph -> { z e. CC | ( ( U / ( L + 1 ) ) ( abs o. - ) z )
    <_ ( L / ( L + 1 ) ) } e. ( Clsd ` ( TopOpen ` CCfld ) ) ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cU cL c1 caddc co cdiv co cc wcel cL
      cL c1 caddc co cdiv co cxr wcel cU cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld ctopn
      cfv ccld cfv wcel cabs cmin ccom cc cxmet cfv wcel wph cnxmet a1i wph cU
      cL c1 caddc co rmschclosed.1 wph cL c1 caddc co wph cL rmschclosed.2
      rmschclosed.3 rmscladd rpcnd wph cL c1 caddc co wph cL rmschclosed.2
      rmschclosed.3 rmscladd rpne0d divcld wph cL cL c1 caddc co cdiv co wph
      cL cL c1 caddc co wph cL rmschclosed.2 wph cc0 c1 cL wph 0red wph 1red
      rmschclosed.2 cc0 c1 clt wbr wph 0lt1 a1i rmschclosed.3 lttrd elrpd wph
      cL rmschclosed.2 rmschclosed.3 rmscladd rpdivcld rpxrd vz cabs cmin ccom
      cU cL c1 caddc co cdiv co cL cL c1 caddc co cdiv co cU cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab ccnfld ctopn cfv cc ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtopn cU cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab eqid blcld syl3anc $.
$}

${
  $d z U $.
  $d z L $.
  $d z Z $.
  rmschel.1 $e |- ( ph -> Z e. CC ) $.
  rmschel.2 $e |- ( ph -> U e. CC ) $.
  rmschel.3 $e |- ( ph -> L e. RR ) $.
  rmschel.4 $e |- ( ph -> 1 < L ) $.
  $( Membership in a scan disk in terms of the complex absolute value. $)
  rmschel $p |- ( ph -> ( Z e. { z e. CC | ( ( U / ( L + 1 ) ) ( abs o. - ) z
    ) <_ ( L / ( L + 1 ) ) } <-> ( abs ` ( ( U / ( L + 1 ) ) - Z ) ) <_ ( L /
    ( L + 1 ) ) ) ) $=
    wph cZ cU cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab wcel cU cL c1 caddc co cdiv co cZ cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr cU cL c1 caddc co cdiv co cZ
      cmin co cabs cfv cL cL c1 caddc co cdiv co cle wbr wph cZ cc wcel cZ cU
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab wcel cU cL c1 caddc co cdiv co cZ cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr wb rmschel.1 cU cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr cU cL c1 caddc
      co cdiv co cZ cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cZ
      cc vz cv cZ wceq cU cL c1 caddc co cdiv co vz cv cabs cmin ccom co cU cL
      c1 caddc co cdiv co cZ cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      vz cv cZ wceq vz cv cZ cU cL c1 caddc co cdiv co cabs cmin ccom vz cv cZ
      wceq id oveq2d breq1d elrab3 syl wph cU cL c1 caddc co cdiv co cZ cabs
      cmin ccom co cU cL c1 caddc co cdiv co cZ cmin co cabs cfv cL cL c1
      caddc co cdiv co cle wph cU cL c1 caddc co cdiv co cc wcel cZ cc wcel cU
      cL c1 caddc co cdiv co cZ cabs cmin ccom co cU cL c1 caddc co cdiv co cZ
      cmin co cabs cfv wceq wph cU cL c1 caddc co rmschel.2 wph cL c1 caddc co
      wph cL rmschel.3 rmschel.4 rmscladd rpcnd wph cL c1 caddc co wph cL
      rmschel.3 rmschel.4 rmscladd rpne0d divcld rmschel.1 cU cL c1 caddc co
      cdiv co cZ cabs cmin ccom cabs cmin ccom eqid cnmetdval syl2anc breq1d
      bitrd $.
$}

${
  $d z U $.
  $d z L $.
  $d z Z $.
  rmschelq.1 $e |- ( ph -> Z e. CC ) $.
  rmschelq.2 $e |- ( ph -> U e. CC ) $.
  rmschelq.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmschelq.4 $e |- ( ph -> L e. RR ) $.
  rmschelq.5 $e |- ( ph -> 1 < L ) $.
  rmschelq.6 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( On the open unit disk membership in the closed disk is exactly the
    one-direction test. $)
  rmschelq $p |- ( ph -> ( Z e. { z e. CC | ( ( U / ( L + 1 ) ) ( abs o. - ) z
    ) <_ ( L / ( L + 1 ) ) } <-> ( ( ( abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs
    ` Z ) ^ 2 ) ) ) <_ L ) ) $=
    wph cZ cU cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab wcel cU cL c1 caddc co cdiv co cZ cmin co
      cabs cfv cL cL c1 caddc co cdiv co cle wbr cU cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wph vz cU
      cL cZ rmschelq.1 rmschelq.2 rmschelq.4 rmschelq.5 rmschel wph cU cL cZ
      rmschelq.1 rmschelq.2 rmschelq.3 rmschelq.4 rmschelq.5 rmschelq.6
      rmschreadle bitr4d $.
$}

${
  $d z L $.
  rmsckcl.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. - )
    z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckcl.2 $e |- ( ph -> L e. RR ) $.
  rmsckcl.3 $e |- ( ph -> 1 < L ) $.
  $( The four-disk layer is a finite intersection of closed subsets of the
    complex plane. $)
  rmsckcl $p |- ( ph -> X e. ( Clsd ` ( TopOpen ` CCfld ) ) ) $=
    wph cX c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab cin cin ccnfld ctopn cfv ccld
      cfv rmsckcl.1 wph c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin
      ccnfld ctopn cfv ccld cfv wcel ci cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab cin ccnfld ctopn cfv ccld cfv wcel c1 cL c1 caddc co cdiv co vz
      cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1
      cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab cin cin ccnfld ctopn cfv ccld cfv wcel wph c1 cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab ccnfld ctopn cfv ccld cfv wcel c1 cneg cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld
      ctopn cfv ccld cfv wcel c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab cin ccnfld ctopn cfv ccld cfv wcel wph vz c1 cL wph 1cnd rmsckcl.2
      rmsckcl.3 rmschclosed wph vz c1 cneg cL wph c1 wph 1cnd negcld rmsckcl.2
      rmsckcl.3 rmschclosed c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      ccnfld ctopn cfv incld syl2anc wph ci cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld ctopn
      cfv ccld cfv wcel ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab ccnfld ctopn cfv ccld cfv
      wcel ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ccnfld
      ctopn cfv ccld cfv wcel wph vz ci cL ci cc wcel wph ax-icn a1i rmsckcl.2
      rmsckcl.3 rmschclosed wph vz ci cneg cL wph ci ci cc wcel wph ax-icn a1i
      negcld rmsckcl.2 rmsckcl.3 rmschclosed ci cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab ccnfld ctopn cfv incld syl2anc c1 cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab cin ccnfld ctopn cfv incld syl2anc eqeltrd $.
$}

${
  $d z L $.
  rmsckss.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. - )
    z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckss.2 $e |- ( ph -> L e. RR ) $.
  rmsckss.3 $e |- ( ph -> 1 < L ) $.
  $( Every point of the layer is a complex number. $)
  rmsckss $p |- ( ph -> X C_ CC ) $=
    wph cX ccnfld ctopn cfv ccld cfv wcel cX cc wss wph vz cL cX rmsckss.1
      rmsckss.2 rmsckss.3 rmsckcl cX ccnfld ctopn cfv cc unicntop cldss syl $.
$}

${
  $d z L $.
  rmsckparts.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / (
    L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  $( Unpack membership in the fourfold intersection into the four separate
    disk memberships. $)
  rmsckparts $p |- ( ph -> ( Z e. X <-> ( ( Z e. { z e. CC | ( ( 1 / ( L + 1 )
    ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } /\ Z e. { z e. CC | ( ( -u 1 / (
    L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) /\ ( Z e. { z e. CC |
    ( ( _i / ( L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } /\ Z e. { z
    e. CC | ( ( -u _i / ( L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } )
    ) ) ) $=
    wph cZ cX wcel cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz
      cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin cin wcel cZ c1 cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa cZ ci cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab wcel cZ ci cneg cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa wa wph cX
      c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv
      co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab cin cin cZ rmsckparts.1 eleq2d cZ c1
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab cin cin wcel cZ c1 cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab cin wcel cZ ci cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab cin wcel wa cZ c1 cL c1 caddc co cdiv co vz
      cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel
      cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc
      co cdiv co cle wbr vz cc crab wcel wa cZ ci cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel cZ
      ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab wcel wa wa cZ c1 cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      cin elin cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin wcel
      cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa
      cZ ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin wcel cZ ci
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab wcel cZ ci cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa cZ c1
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab elin cZ ci cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab elin anbi12i bitri bitrdi $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckin.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. - )
    z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckin.2 $e |- ( ph -> L e. RR ) $.
  rmsckin.3 $e |- ( ph -> 1 < L ) $.
  rmsckin.4 $e |- ( ph -> Z e. X ) $.
  $( The entire closed scan layer lies in the open unit disk. $)
  rmsckin $p |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cZ cc wcel cZ cabs cfv c1 clt wbr wa cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cX cc cZ wph vz cL cX
      rmsckin.1 rmsckin.2 rmsckin.3 rmsckss rmsckin.4 sseldd wph c1 cL cZ wph
      cX cc cZ wph vz cL cX rmsckin.1 rmsckin.2 rmsckin.3 rmsckss rmsckin.4
      sseldd wph 1cnd c1 cabs cfv c1 wceq wph abs1 a1i rmsckin.2 rmsckin.3 wph
      cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab wcel c1 cL c1 caddc co cdiv co cZ cmin co
      cabs cfv cL cL c1 caddc co cdiv co cle wbr wph cZ c1 cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab wcel wph cZ c1 cL c1 caddc co cdiv
      co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab wcel wa cZ ci cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab
      wcel cZ ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab wcel wa wph cZ cX wcel cZ c1 cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa cZ ci cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab wcel cZ ci cneg cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa wa
      rmsckin.4 wph vz cL cX cZ rmsckin.1 rmsckparts mpbid simpld simpld wph
      vz c1 cL cZ wph cX cc cZ wph vz cL cX rmsckin.1 rmsckin.2 rmsckin.3
      rmsckss rmsckin.4 sseldd wph 1cnd rmsckin.2 rmsckin.3 rmschel mpbid wph
      cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc
      co cdiv co cle wbr vz cc crab wcel c1 cneg cL c1 caddc co cdiv co cZ
      cmin co cabs cfv cL cL c1 caddc co cdiv co cle wbr wph cZ c1 cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wph cZ c1 cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa cZ ci cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab wcel cZ ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co
      cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa wph cZ cX wcel cZ
      c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv
      co cle wbr vz cc crab wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa cZ ci
      cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab wcel cZ ci cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa wa
      rmsckin.4 wph vz cL cX cZ rmsckin.1 rmsckparts mpbid simpld simprd wph
      vz c1 cneg cL cZ wph cX cc cZ wph vz cL cX rmsckin.1 rmsckin.2 rmsckin.3
      rmsckss rmsckin.4 sseldd wph c1 wph 1cnd negcld rmsckin.2 rmsckin.3
      rmschel mpbid rmschin jca cZ rmdkbel sylibr $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckread.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. -
    ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) )
    ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L +
    1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckread.2 $e |- ( ph -> L e. RR ) $.
  rmsckread.3 $e |- ( ph -> 1 < L ) $.
  rmsckread.4 $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( Inside the unit disk, simultaneous passage of the four Cayley tests is
    equivalent to membership in the scan layer. $)
  rmsckread $p |- ( ph -> ( Z e. X <-> ( ( ( ( ( abs ` ( 1 - Z ) ) ^ 2 ) / ( 1
    - ( ( abs ` Z ) ^ 2 ) ) ) <_ L /\ ( ( ( abs ` ( -u 1 - Z ) ) ^ 2 ) / ( 1 -
    ( ( abs ` Z ) ^ 2 ) ) ) <_ L ) /\ ( ( ( ( abs ` ( _i - Z ) ) ^ 2 ) / ( 1 -
    ( ( abs ` Z ) ^ 2 ) ) ) <_ L /\ ( ( ( abs ` ( -u _i - Z ) ) ^ 2 ) / ( 1 -
    ( ( abs ` Z ) ^ 2 ) ) ) <_ L ) ) ) ) $=
    wph cZ cX wcel cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc crab wcel cZ c1 cneg cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab wcel wa cZ ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL
      c1 caddc co cdiv co cle wbr vz cc crab wcel cZ ci cneg cL c1 caddc co
      cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc
      crab wcel wa wa c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa wa wph vz cL cX cZ rmsckread.1 rmsckparts wph cZ
      c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv
      co cle wbr vz cc crab wcel cZ c1 cneg cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel wa c1 cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr wa cZ ci cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel cZ ci
      cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab wcel wa ci cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wph cZ c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab wcel c1 cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr cZ c1 cneg cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab wcel c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr wph vz c1 cL cZ wph cZ cc wcel
      cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ
      cc wcel cZ cabs cfv c1 clt wbr wa rmsckread.4 cZ rmdkbel sylib simpld
      wph 1cnd c1 cabs cfv c1 wceq wph abs1 a1i rmsckread.2 rmsckread.3 wph cZ
      cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co
      wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmsckread.4 cZ rmdkbel sylib
      simprd rmschelq wph vz c1 cneg cL cZ wph cZ cc wcel cZ cabs cfv c1 clt
      wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv
      c1 clt wbr wa rmsckread.4 cZ rmdkbel sylib simpld wph c1 wph 1cnd negcld
      wph c1 cneg cabs cfv c1 cabs cfv c1 wph c1 wph 1cnd absnegd c1 cabs cfv
      c1 wceq wph abs1 a1i eqtrd rmsckread.2 rmsckread.3 wph cZ cc wcel cZ
      cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc
      wcel cZ cabs cfv c1 clt wbr wa rmsckread.4 cZ rmdkbel sylib simprd
      rmschelq anbi12d wph cZ ci cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab wcel ci cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr cZ
      ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab wcel ci cneg cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wph vz ci cL cZ wph
      cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmsckread.4 cZ rmdkbel
      sylib simpld ci cc wcel wph ax-icn a1i ci cabs cfv c1 wceq wph absi a1i
      rmsckread.2 rmsckread.3 wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0
      c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmsckread.4 cZ rmdkbel sylib simprd rmschelq wph vz ci cneg cL cZ wph cZ
      cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co
      wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmsckread.4 cZ rmdkbel sylib
      simpld wph ci ci cc wcel wph ax-icn a1i negcld wph ci cneg cabs cfv ci
      cabs cfv c1 wph ci ci cc wcel wph ax-icn a1i absnegd ci cabs cfv c1 wceq
      wph absi a1i eqtrd rmsckread.2 rmsckread.3 wph cZ cc wcel cZ cabs cfv c1
      clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs
      cfv c1 clt wbr wa rmsckread.4 cZ rmdkbel sylib simprd rmschelq anbi12d
      anbi12d bitrd $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckel.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. - )
    z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckel.2 $e |- ( ph -> L e. RR ) $.
  rmsckel.3 $e |- ( ph -> 1 < L ) $.
  $( Exact four-reading description of the closed geometric layer. The unit
    disk condition is part of the conclusion. $)
  rmsckel $p |- ( ph -> ( Z e. X <-> ( Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) /\
    ( ( ( ( ( abs ` ( 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) <_ L /\
    ( ( ( abs ` ( -u 1 - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) <_ L ) /\
    ( ( ( ( abs ` ( _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) <_ L /\ (
    ( ( abs ` ( -u _i - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) <_ L ) ) )
    ) ) $=
    wph cZ cX wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      wph cZ cX wcel wa cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph
      cZ cX wcel wa vz cL cX cZ wph cX c1 cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin
      cin wceq cZ cX wcel rmsckel.1 adantr wph cL cr wcel cZ cX wcel rmsckel.2
      adantr wph c1 cL clt wbr cZ cX wcel rmsckel.3 adantr wph cZ cX wcel
      simpr rmsckin wph cZ cX wcel wa cZ cX wcel c1 cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cX wcel
      simpr wph cZ cX wcel wa vz cL cX cZ wph cX c1 cL c1 caddc co cdiv co vz
      cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1
      cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co
      cdiv co cle wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc
      co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz
      cc crab cin cin wceq cZ cX wcel rmsckel.1 adantr wph cL cr wcel cZ cX
      wcel rmsckel.2 adantr wph c1 cL clt wbr cZ cX wcel rmsckel.3 adantr wph
      cZ cX wcel wa vz cL cX cZ wph cX c1 cL c1 caddc co cdiv co vz cv cabs
      cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1
      caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle
      wbr vz cc crab cin ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin
      cin wceq cZ cX wcel rmsckel.1 adantr wph cL cr wcel cZ cX wcel rmsckel.2
      adantr wph c1 cL clt wbr cZ cX wcel rmsckel.3 adantr wph cZ cX wcel
      simpr rmsckin rmsckread mpbid jca wph cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin
      co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr wa wa wa wa cZ cX wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cc0 c1 cabs cmin ccom
      cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa wa wa wa cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa wa wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1
      cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa
      simpr simprd wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa wa
      vz cL cX cZ wph cX c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL
      cL c1 caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co
      vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin
      ci cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv
      co cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin
      ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin cin wceq cZ cc0
      c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv
      c2 cexp co cmin co cdiv co cL cle wbr wa wa wa rmsckel.1 adantr wph cL
      cr wcel cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wa rmsckel.2
      adantr wph c1 cL clt wbr cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ
      cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL
      cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      wa wa rmsckel.3 adantr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      wa wa wa cZ cc0 c1 cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr wa ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp
      co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa wa wph cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs
      cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa
      ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv
      co cL cle wbr ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr wa wa wa simpr simpld rmsckread
      mpbird impbida $.
$}

${
  $d z L $.
  $d x X $.
  $d x L $.
  $d x ph $.
  $d x z $.
  rmsckdisk.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. -
    ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) )
    ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L +
    1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckdisk.2 $e |- ( ph -> L e. RR ) $.
  rmsckdisk.3 $e |- ( ph -> 1 < L ) $.
  $( The closed layer is a subset of the open unit disk. $)
  rmsckdisk $p |- ( ph -> X C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph vx cX cc0 c1 cabs cmin ccom cbl cfv co wph vx cv cX wcel wa vz cL cX
      vx cv wph cX c1 cL c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1
      caddc co cdiv co cle wbr vz cc crab c1 cneg cL c1 caddc co cdiv co vz cv
      cabs cmin ccom co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin ci cL
      c1 caddc co cdiv co vz cv cabs cmin ccom co cL cL c1 caddc co cdiv co
      cle wbr vz cc crab ci cneg cL c1 caddc co cdiv co vz cv cabs cmin ccom
      co cL cL c1 caddc co cdiv co cle wbr vz cc crab cin cin wceq vx cv cX
      wcel rmsckdisk.1 adantr wph cL cr wcel vx cv cX wcel rmsckdisk.2 adantr
      wph c1 cL clt wbr vx cv cX wcel rmsckdisk.3 adantr wph vx cv cX wcel
      simpr rmsckin ssd $.
$}

${
  $d r x $.
  $d x X $.
  $d r X $.
  $d x ph $.
  rmsccmp.1 $e |- ( ph -> X e. ( Clsd ` ( TopOpen ` CCfld ) ) ) $.
  rmsccmp.2 $e |- ( ph -> X C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( By the complex Heine-Borel theorem, a closed subset of the complex plane
    contained in the open unit disk is compact. $)
  rmsccmp $p |- ( ph -> ( ( TopOpen ` CCfld ) |`t X ) e. Comp ) $=
    wph ccnfld ctopn cfv cX crest co ccmp wcel cX ccnfld ctopn cfv ccld cfv
      wcel vx cv cabs cfv vr cv cle wbr vx cX wral vr cr wrex wa wph cX ccnfld
      ctopn cfv ccld cfv wcel vx cv cabs cfv vr cv cle wbr vx cX wral vr cr
      wrex rmsccmp.1 wph c1 cr wcel vx cv cabs cfv c1 cle wbr vx cX wral wa vx
      cv cabs cfv vr cv cle wbr vx cX wral vr cr wrex wph c1 cr wcel vx cv
      cabs cfv c1 cle wbr vx cX wral wph 1red wph vx cv cabs cfv c1 cle wbr vx
      cX wph vx cv cX wcel wa vx cv cabs cfv c1 wph vx cv cX wcel wa vx cv wph
      vx cv cX wcel wa vx cv cc wcel vx cv cabs cfv c1 clt wbr wph vx cv cX
      wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cc wcel vx cv
      cabs cfv c1 clt wbr wa wph cX cc0 c1 cabs cmin ccom cbl cfv co vx cv
      rmsccmp.2 sselda vx cv rmdkbel sylib simpld abscld wph c1 cr wcel vx cv
      cX wcel wph 1red adantr wph vx cv cX wcel wa vx cv cc wcel vx cv cabs
      cfv c1 clt wbr wph vx cv cX wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr wa wph cX cc0 c1 cabs
      cmin ccom cbl cfv co vx cv rmsccmp.2 sselda vx cv rmdkbel sylib simprd
      ltled ralrimiva jca vx cv cabs cfv vr cv cle wbr vx cX wral vx cv cabs
      cfv c1 cle wbr vx cX wral vr c1 cr vr cv c1 wceq vx cv cabs cfv vr cv
      cle wbr vx cv cabs cfv c1 cle wbr vx cX vr cv c1 wceq vr cv c1 vx cv
      cabs cfv cle vr cv c1 wceq id breq2d ralbidv rspcev syl jca wph cX cc
      wss ccnfld ctopn cfv cX crest co ccmp wcel cX ccnfld ctopn cfv ccld cfv
      wcel vx cv cabs cfv vr cv cle wbr vx cX wral vr cr wrex wa wb wph cX cc0
      c1 cabs cmin ccom cbl cfv co cc rmsccmp.2 rmdkbss sstrdi vx ccnfld ctopn
      cfv cX crest co ccnfld ctopn cfv cX vr ccnfld ctopn cfv eqid ccnfld
      ctopn cfv cX crest co eqid cnheibor syl mpbird $.
$}

${
  $d z L $.
  rmsckcmp.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o. -
    ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) ( abs
    o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1 ) )
    ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / ( L +
    1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckcmp.2 $e |- ( ph -> L e. RR ) $.
  rmsckcmp.3 $e |- ( ph -> 1 < L ) $.
  $( The four-disk Cayley scan layer is compact in the usual complex topology.
    $)
  rmsckcmp $p |- ( ph -> ( ( TopOpen ` CCfld ) |`t X ) e. Comp ) $=
    wph cX wph vz cL cX rmsckcmp.1 rmsckcmp.2 rmsckcmp.3 rmsckcl wph vz cL cX
      rmsckcmp.1 rmsckcmp.2 rmsckcmp.3 rmsckdisk rmsccmp $.
$}

${
  $d z L $.
  $d z Z $.
  rmsckinner.1 $e |- ( ph -> X = ( ( { z e. CC | ( ( 1 / ( L + 1 ) ) ( abs o.
    - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u 1 / ( L + 1 ) ) (
    abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) i^i ( { z e. CC | ( ( _i / ( L + 1
    ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } i^i { z e. CC | ( ( -u _i / (
    L + 1 ) ) ( abs o. - ) z ) <_ ( L / ( L + 1 ) ) } ) ) ) $.
  rmsckinner.2 $e |- ( ph -> L e. RR ) $.
  rmsckinner.3 $e |- ( ph -> 1 < L ) $.
  rmsckinner.4 $e |- ( ph -> Z e. CC ) $.
  rmsckinner.5 $e |- ( ph -> ( abs ` Z ) <_ ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( The entire closed disk of inner radius is contained in the four-disk
    layer. $)
  rmsckinner $p |- ( ph -> Z e. X ) $=
    wph cZ cX wcel c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co
      cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co cabs cfv
      c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg
      cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co
      cL cle wbr wa wa wph c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2
      cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2 cexp
      co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wa ci cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr
      ci cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr wa wph c1 cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr c1 cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wph c1 cL
      cZ rmsckinner.4 wph 1cnd c1 cabs cfv c1 wceq wph abs1 a1i rmsckinner.2
      rmsckinner.3 rmsckinner.5 rmscan wph c1 cneg cL cZ rmsckinner.4 wph c1
      wph 1cnd negcld wph c1 cneg cabs cfv c1 cabs cfv c1 wph c1 wph 1cnd
      absnegd c1 cabs cfv c1 wceq wph abs1 a1i eqtrd rmsckinner.2 rmsckinner.3
      rmsckinner.5 rmscan jca wph ci cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr ci cneg cZ cmin co cabs cfv c2
      cexp co c1 cZ cabs cfv c2 cexp co cmin co cdiv co cL cle wbr wph ci cL
      cZ rmsckinner.4 ci cc wcel wph ax-icn a1i ci cabs cfv c1 wceq wph absi
      a1i rmsckinner.2 rmsckinner.3 rmsckinner.5 rmscan wph ci cneg cL cZ
      rmsckinner.4 wph ci ci cc wcel wph ax-icn a1i negcld wph ci cneg cabs
      cfv ci cabs cfv c1 wph ci ci cc wcel wph ax-icn a1i absnegd ci cabs cfv
      c1 wceq wph absi a1i eqtrd rmsckinner.2 rmsckinner.3 rmsckinner.5 rmscan
      jca jca wph vz cL cX cZ rmsckinner.1 rmsckinner.2 rmsckinner.3 wph cZ cc
      wcel cZ cabs cfv c1 clt wbr wa cZ cc0 c1 cabs cmin ccom cbl cfv co wcel
      wph cZ cc wcel cZ cabs cfv c1 clt wbr rmsckinner.4 wph cZ cabs cfv cL c1
      cmin co cL c1 caddc co cdiv co c1 wph cZ rmsckinner.4 abscld wph cL c1
      cmin co cL c1 caddc co cdiv co wph cL rmsckinner.2 rmsckinner.3 rmscrhop
      rpred wph 1red rmsckinner.5 wph cL rmsckinner.2 rmsckinner.3 rmscrhol
      lelttrd jca cZ rmdkbel sylibr rmsckread mpbird $.
$}

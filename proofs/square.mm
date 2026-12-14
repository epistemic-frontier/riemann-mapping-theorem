${
  rmexpsub.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmexpsub.2 $e |- ( ph -> -. 0 e. A ) $.
  $( An open set avoiding zero lies in the punctured plane. $)
  rmexpsub $p |- ( ph -> A C_ ( CC \ { 0 } ) ) $=
    wph cA cc wss cc0 cA wcel wn cA cc cc0 csn cdif wss wph ccnfld ctopn cfv
      cc ctopon cfv wcel cA ccnfld ctopn cfv wcel cA cc wss ccnfld ctopn cfv
      cc ctopon cfv wcel wph ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon
      a1i rmexpsub.1 cA ccnfld ctopn cfv cc toponss syl2anc rmexpsub.2 cA cc
      cc0 ssdifsn sylanbrc $.
  $( An open set avoiding zero is relatively open in the punctured plane. $)
  rmexpopn $p |- ( ph -> A e. ( ( TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) ) $=
    wph cA ccnfld ctopn cfv wcel cA cc cc0 csn cdif wss cA ccnfld ctopn cfv cc
      cc0 csn cdif crest co wcel rmexpsub.1 wph cA rmexpsub.1 rmexpsub.2
      rmexpsub ccnfld ctopn cfv ctop wcel cc cc0 csn cdif ccnfld ctopn cfv
      wcel cA ccnfld ctopn cfv cc cc0 csn cdif crest co wcel cA ccnfld ctopn
      cfv wcel cA cc cc0 csn cdif wss wa wb ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldtop cnn0opn cc cc0 csn cdif cA ccnfld ctopn cfv restopn2 mp2an
      sylanbrc $.
  rmexpcn.1 $e |- ( ph -> G e. ( A -cn-> CC ) ) $.
  rmexpcn.2 $e |- ( ph -> -. 0 e. ran G ) $.
  $( Transfer a nonvanishing continuous function to the subspace topologies of
    the punctured plane. $)
  rmexpcn $p |- ( ph -> G e. ( ( ( ( TopOpen ` CCfld ) |`t ( CC \ { 0 } ) )
    |`t A ) Cn ( ( TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) ) ) $=
    wph cG ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc cc0 csn cdif crest
      co ccn co ccnfld ctopn cfv cc cc0 csn cdif crest co cA crest co ccnfld
      ctopn cfv cc cc0 csn cdif crest co ccn co wph cG cA cc cc0 csn cdif
      ccncf co ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc cc0 csn cdif
      crest co ccn co wph cA cG wph ccnfld ctopn cfv cc ctopon cfv wcel cA
      ccnfld ctopn cfv wcel cA cc wss ccnfld ctopn cfv cc ctopon cfv wcel wph
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon a1i rmexpsub.1 cA
      ccnfld ctopn cfv cc toponss syl2anc rmexpcn.1 rmexpcn.2 rmexnz wph cA cc
      wss cc cc0 csn cdif cc wss cA cc cc0 csn cdif ccncf co ccnfld ctopn cfv
      cA crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccn co wceq wph
      ccnfld ctopn cfv cc ctopon cfv wcel cA ccnfld ctopn cfv wcel cA cc wss
      ccnfld ctopn cfv cc ctopon cfv wcel wph ccnfld ctopn cfv ccnfld ctopn
      cfv eqid cnfldtopon a1i rmexpsub.1 cA ccnfld ctopn cfv cc toponss
      syl2anc cc cc0 csn cdif cc wss wph cc cc0 csn difss a1i cA cc cc0 csn
      cdif ccnfld ctopn cfv ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc
      cc0 csn cdif crest co ccnfld ctopn cfv eqid ccnfld ctopn cfv cA crest co
      eqid ccnfld ctopn cfv cc cc0 csn cdif crest co eqid cncfcn syl2anc
      eleqtrd wph ccnfld ctopn cfv cc cc0 csn cdif crest co cA crest co ccnfld
      ctopn cfv cA crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccn wph
      ccnfld ctopn cfv ctop wcel cA cc cc0 csn cdif wss cc cc0 csn cdif ccnfld
      ctopn cfv wcel ccnfld ctopn cfv cc cc0 csn cdif crest co cA crest co
      ccnfld ctopn cfv cA crest co wceq ccnfld ctopn cfv ctop wcel wph ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtop a1i wph cA rmexpsub.1
      rmexpsub.2 rmexpsub cc cc0 csn cdif ccnfld ctopn cfv wcel wph cnn0opn
      a1i cA cc cc0 csn cdif ccnfld ctopn cfv ctop ccnfld ctopn cfv restabs
      syl3anc oveq1d eleqtrrd $.
$}

${
  $d x y z $.
  $d x ph $.
  $d y ph $.
  $d y U $.
  $d y G $.
  $d y H $.
  $d z ph $.
  $d z U $.
  $d z G $.
  $d z H $.
  rmexsqcovlem.1 $e |- ( ( ph /\ x e. ( CC \ { 0 } ) ) -> U e. ( TopOpen `
    CCfld ) ) $.
  rmexsqcovlem.2 $e |- ( ( ph /\ x e. ( CC \ { 0 } ) ) -> -. 0 e. U ) $.
  rmexsqcovlem.3 $e |- ( ( ph /\ x e. ( CC \ { 0 } ) ) -> G e. ( U -cn-> CC )
    ) $.
  rmexsqcovlem.4 $e |- ( ( ph /\ x e. ( CC \ { 0 } ) ) -> H e. ( U -cn-> CC )
    ) $.
  rmexsqcovaux.1 $e |- ( ( ( ph /\ x e. ( CC \ { 0 } ) ) /\ y e. U ) -> ( ( G
    ` y ) ^ 2 ) = y ) $.
  rmexsqcovaux.2 $e |- ( ( ( ph /\ x e. ( CC \ { 0 } ) ) /\ y e. U ) -> ( H `
    y ) = -u ( G ` y ) ) $.
  rmexsqcovlem.5 $e |- ( ( ph /\ x e. ( CC \ { 0 } ) ) -> x e. U ) $.
  $( Opposite local sections on neighbourhoods avoiding zero furnish two
    sheets and hence a covering by the square map. $)
  rmexsqcovlem $p |- ( ph -> ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( (
    TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t (
    CC \ { 0 } ) ) ) ) $=
    wph vx cG crn cH crn cU vz cc cc0 csn cdif vz cv c2 cexp co cmpt ccnfld
      ctopn cfv cc cc0 csn cdif crest co cc cc0 csn cdif ccnfld ctopn cfv cc
      cc0 csn cdif crest co cc cc0 csn cdif ctopon cfv wcel wph ccnfld ctopn
      cfv cc ctopon cfv wcel cc cc0 csn cdif cc wss ccnfld ctopn cfv cc cc0
      csn cdif crest co cc cc0 csn cdif ctopon cfv wcel ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtopon cc cc0 csn difss cc cc0 csn cdif ccnfld
      ctopn cfv cc resttopon mp2an a1i vz cc cc0 csn cdif vz cv c2 cexp co
      cmpt ccnfld ctopn cfv cc cc0 csn cdif crest co ccnfld ctopn cfv cc cc0
      csn cdif crest co ccn co wcel wph vz rmmbsqcn a1i wph vx cv cc cc0 csn
      cdif wcel wa cU rmexsqcovlem.1 rmexsqcovlem.2 rmexpopn rmexsqcovlem.5
      wph vx cv cc cc0 csn cdif wcel wa cG crn cU vz cc cc0 csn cdif vz cv c2
      cexp co cmpt cH ccnfld ctopn cfv cc cc0 csn cdif crest co cc cc0 csn
      cdif ccnfld ctopn cfv cc cc0 csn cdif crest co cc cc0 csn cdif ctopon
      cfv wcel wph vx cv cc cc0 csn cdif wcel wa ccnfld ctopn cfv cc ctopon
      cfv wcel cc cc0 csn cdif cc wss ccnfld ctopn cfv cc cc0 csn cdif crest
      co cc cc0 csn cdif ctopon cfv wcel ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldtopon cc cc0 csn difss cc cc0 csn cdif ccnfld ctopn cfv cc
      resttopon mp2an a1i vz cc cc0 csn cdif vz cv c2 cexp co cmpt ccnfld
      ctopn cfv cc cc0 csn cdif crest co ccnfld ctopn cfv cc cc0 csn cdif
      crest co ccn co wcel wph vx cv cc cc0 csn cdif wcel wa vz rmmbsqcn a1i
      wph vx cv cc cc0 csn cdif wcel wa cU rmexsqcovlem.1 rmexsqcovlem.2
      rmexpopn wph vx cv cc cc0 csn cdif wcel wa cU cH rmexsqcovlem.1
      rmexsqcovlem.2 rmexsqcovlem.4 wph vx cv cc cc0 csn cdif wcel wa vy cU cG
      cH rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4
      rmexsqcovaux.1 rmexsqcovaux.2 rmmbrnh rmexpcn wph vx cv cc cc0 csn cdif
      wcel wa vy vz cU cG cH rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3
      rmexsqcovlem.4 rmexsqcovaux.1 rmexsqcovaux.2 rmmbcoh ccnfld ctopn cfv cc
      cc0 csn cdif crest co cha wcel wph vx cv cc cc0 csn cdif wcel wa ccnfld
      ctopn cfv cha wcel cc cc0 csn cdif ccnfld ctopn cfv wcel ccnfld ctopn
      cfv cc cc0 csn cdif crest co cha wcel ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldhaus cnn0opn cc cc0 csn cdif ccnfld ctopn cfv ccnfld ctopn cfv
      resthaus mp2an a1i wph vx cv cc cc0 csn cdif wcel wa vy cU cG cH
      rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4
      rmexsqcovaux.1 rmexsqcovaux.2 rmmbapart wph vx cv cc cc0 csn cdif wcel
      wa vy vz cU cG cH rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3
      rmexsqcovlem.4 rmexsqcovaux.1 rmexsqcovaux.2 rmmbfull rmexsopn wph vx cv
      cc cc0 csn cdif wcel wa cH crn cU vz cc cc0 csn cdif vz cv c2 cexp co
      cmpt cG ccnfld ctopn cfv cc cc0 csn cdif crest co cc cc0 csn cdif ccnfld
      ctopn cfv cc cc0 csn cdif crest co cc cc0 csn cdif ctopon cfv wcel wph
      vx cv cc cc0 csn cdif wcel wa ccnfld ctopn cfv cc ctopon cfv wcel cc cc0
      csn cdif cc wss ccnfld ctopn cfv cc cc0 csn cdif crest co cc cc0 csn
      cdif ctopon cfv wcel ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon
      cc cc0 csn difss cc cc0 csn cdif ccnfld ctopn cfv cc resttopon mp2an a1i
      vz cc cc0 csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn
      cdif crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccn co wcel wph
      vx cv cc cc0 csn cdif wcel wa vz rmmbsqcn a1i wph vx cv cc cc0 csn cdif
      wcel wa cU rmexsqcovlem.1 rmexsqcovlem.2 rmexpopn wph vx cv cc cc0 csn
      cdif wcel wa cU cG rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3 wph vx
      cv cc cc0 csn cdif wcel wa vy cU cG cH rmexsqcovlem.1 rmexsqcovlem.2
      rmexsqcovlem.3 rmexsqcovlem.4 rmexsqcovaux.1 rmexsqcovaux.2 rmmbrng
      rmexpcn wph vx cv cc cc0 csn cdif wcel wa vy vz cU cG cH rmexsqcovlem.1
      rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4 rmexsqcovaux.1
      rmexsqcovaux.2 rmmbcog ccnfld ctopn cfv cc cc0 csn cdif crest co cha
      wcel wph vx cv cc cc0 csn cdif wcel wa ccnfld ctopn cfv cha wcel cc cc0
      csn cdif ccnfld ctopn cfv wcel ccnfld ctopn cfv cc cc0 csn cdif crest co
      cha wcel ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldhaus cnn0opn cc cc0
      csn cdif ccnfld ctopn cfv ccnfld ctopn cfv resthaus mp2an a1i wph vx cv
      cc cc0 csn cdif wcel wa cH crn cG crn cin cG crn cH crn cin c0 cH crn cG
      crn incom wph vx cv cc cc0 csn cdif wcel wa vy cU cG cH rmexsqcovlem.1
      rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4 rmexsqcovaux.1
      rmexsqcovaux.2 rmmbapart eqtrid wph vx cv cc cc0 csn cdif wcel wa cH crn
      cG crn cun cG crn cH crn cun vz cc cc0 csn cdif vz cv c2 cexp co cmpt
      ccnv cU cima cH crn cG crn uncom wph vx cv cc cc0 csn cdif wcel wa vy vz
      cU cG cH rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4
      rmexsqcovaux.1 rmexsqcovaux.2 rmmbfull eqtrid rmexsopn wph vx cv cc cc0
      csn cdif wcel wa vy cU cG cH rmexsqcovlem.1 rmexsqcovlem.2
      rmexsqcovlem.3 rmexsqcovlem.4 rmexsqcovaux.1 rmexsqcovaux.2 rmmbapart
      wph vx cv cc cc0 csn cdif wcel wa vy vz cU cG cH rmexsqcovlem.1
      rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4 rmexsqcovaux.1
      rmexsqcovaux.2 rmmbfull wph vx cv cc cc0 csn cdif wcel wa cU vz cc cc0
      csn cdif vz cv c2 cexp co cmpt cG ccnfld ctopn cfv cc cc0 csn cdif crest
      co cc cc0 csn cdif ccnfld ctopn cfv cc cc0 csn cdif crest co cc cc0 csn
      cdif ctopon cfv wcel wph vx cv cc cc0 csn cdif wcel wa ccnfld ctopn cfv
      cc ctopon cfv wcel cc cc0 csn cdif cc wss ccnfld ctopn cfv cc cc0 csn
      cdif crest co cc cc0 csn cdif ctopon cfv wcel ccnfld ctopn cfv ccnfld
      ctopn cfv eqid cnfldtopon cc cc0 csn difss cc cc0 csn cdif ccnfld ctopn
      cfv cc resttopon mp2an a1i vz cc cc0 csn cdif vz cv c2 cexp co cmpt
      ccnfld ctopn cfv cc cc0 csn cdif crest co ccnfld ctopn cfv cc cc0 csn
      cdif crest co ccn co wcel wph vx cv cc cc0 csn cdif wcel wa vz rmmbsqcn
      a1i wph vx cv cc cc0 csn cdif wcel wa cU rmexsqcovlem.1 rmexsqcovlem.2
      rmexpopn wph vx cv cc cc0 csn cdif wcel wa cU cG rmexsqcovlem.1
      rmexsqcovlem.2 rmexsqcovlem.3 wph vx cv cc cc0 csn cdif wcel wa vy cU cG
      cH rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4
      rmexsqcovaux.1 rmexsqcovaux.2 rmmbrng rmexpcn wph vx cv cc cc0 csn cdif
      wcel wa vy vz cU cG cH rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.3
      rmexsqcovlem.4 rmexsqcovaux.1 rmexsqcovaux.2 rmmbcog rmexshmeo wph vx cv
      cc cc0 csn cdif wcel wa cU vz cc cc0 csn cdif vz cv c2 cexp co cmpt cH
      ccnfld ctopn cfv cc cc0 csn cdif crest co cc cc0 csn cdif ccnfld ctopn
      cfv cc cc0 csn cdif crest co cc cc0 csn cdif ctopon cfv wcel wph vx cv
      cc cc0 csn cdif wcel wa ccnfld ctopn cfv cc ctopon cfv wcel cc cc0 csn
      cdif cc wss ccnfld ctopn cfv cc cc0 csn cdif crest co cc cc0 csn cdif
      ctopon cfv wcel ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon cc cc0
      csn difss cc cc0 csn cdif ccnfld ctopn cfv cc resttopon mp2an a1i vz cc
      cc0 csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn cdif
      crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccn co wcel wph vx cv
      cc cc0 csn cdif wcel wa vz rmmbsqcn a1i wph vx cv cc cc0 csn cdif wcel
      wa cU rmexsqcovlem.1 rmexsqcovlem.2 rmexpopn wph vx cv cc cc0 csn cdif
      wcel wa cU cH rmexsqcovlem.1 rmexsqcovlem.2 rmexsqcovlem.4 wph vx cv cc
      cc0 csn cdif wcel wa vy cU cG cH rmexsqcovlem.1 rmexsqcovlem.2
      rmexsqcovlem.3 rmexsqcovlem.4 rmexsqcovaux.1 rmexsqcovaux.2 rmmbrnh
      rmexpcn wph vx cv cc cc0 csn cdif wcel wa vy vz cU cG cH rmexsqcovlem.1
      rmexsqcovlem.2 rmexsqcovlem.3 rmexsqcovlem.4 rmexsqcovaux.1
      rmexsqcovaux.2 rmmbcoh rmexshmeo rmexcover $.
$}

${
  $d x y z t u v $.
  $( The squaring map is a covering of the punctured complex plane.  Rotate
    the slit at each nonzero point before taking the two local square roots.
    $)
  rmexsqcov $p |- ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( ( TopOpen `
    CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t ( CC \ { 0 }
    ) ) ) $=
    wtru vz cc cc0 csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn
      cdif crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccvm co wcel tru
      wtru vx vv vz vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co
      cdif cima vt cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0
      cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv
      co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom ccom vu vy cc vy cv
      vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vu cv vt cc vx cv
      csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc
      vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0
      cioc co cdif cima cres ccom ccom cfv cneg cmpt wtru vx cv cc cc0 csn
      cdif wcel wa vy vx cv cc cmnf cc0 cioc co cdif vy cc vy cv vx cv cdiv co
      cmpt ccnv cc cmnf cc0 cioc co cdif cima vy cc vy cv vx cv cdiv co cmpt
      cc cmnf cc0 cioc co cdif eqid vy cc vy cv vx cv cdiv co cmpt eqid vy cc
      vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima eqid wtru vx
      cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc wcel wtru
      vx cv cc cc0 csn cdif wcel simpr vx cv cc cc0 csn eldifi syl wtru vx cv
      cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc0 wne wtru vx
      cv cc cc0 csn cdif wcel simpr vx cv cc cc0 eldifsni syl rmrtsectop wtru
      vx cv cc cc0 csn cdif wcel wa vy vx cv cc cmnf cc0 cioc co cdif vy cc vy
      cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vy cc vy cv vx
      cv cdiv co cmpt cc cmnf cc0 cioc co cdif eqid vy cc vy cv vx cv cdiv co
      cmpt eqid vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif
      cima eqid wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel
      vx cv cc wcel wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc cc0 csn
      eldifi syl wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel
      vx cv cc0 wne wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc cc0
      eldifsni syl rmrtsectnz wtru vx cv cc cc0 csn cdif wcel wa vy vt vx cv
      cc cmnf cc0 cioc co cdif vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0
      cioc co cdif cima vt cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf
      cc0 cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv
      cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom ccom vy cc vy
      cv vx cv cdiv co cmpt cc cmnf cc0 cioc co cdif eqid vy cc vy cv vx cv
      cdiv co cmpt eqid vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc
      co cdif cima eqid wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn
      cdif wcel vx cv cc wcel wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc
      cc0 csn eldifi syl wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn
      cdif wcel vx cv cc0 wne wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc
      cc0 eldifsni syl vt cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf
      cc0 cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv
      cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom ccom eqid
      rmrtsectcn wtru vx cv cc cc0 csn cdif wcel wa vu vy vt vx cv cc cmnf cc0
      cioc co cdif vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co
      cdif cima vt cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0
      cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv
      co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom ccom vu vy cc vy cv
      vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vu cv vt cc vx cv
      csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc
      vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0
      cioc co cdif cima cres ccom ccom cfv cneg cmpt vy cc vy cv vx cv cdiv co
      cmpt cc cmnf cc0 cioc co cdif eqid vy cc vy cv vx cv cdiv co cmpt eqid
      vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima eqid
      wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc
      wcel wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc cc0 csn eldifi syl
      wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc0
      wne wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc cc0 eldifsni syl vt
      cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif
      cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv
      cc cmnf cc0 cioc co cdif cima cres ccom ccom eqid vu vy cc vy cv vx cv
      cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vu cv vt cc vx cv csqrt
      cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv
      vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc
      co cdif cima cres ccom ccom cfv cneg cmpt eqid rmrtsectneg wtru vx cv cc
      cc0 csn cdif wcel wa vv vy vt vx cv cc cmnf cc0 cioc co cdif vy cc vy cv
      vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vt cc vx cv csqrt
      cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv
      vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc
      co cdif cima cres ccom ccom vy cc vy cv vx cv cdiv co cmpt cc cmnf cc0
      cioc co cdif eqid vy cc vy cv vx cv cdiv co cmpt eqid vy cc vy cv vx cv
      cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima eqid wtru vx cv cc cc0
      csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc wcel wtru vx cv cc
      cc0 csn cdif wcel simpr vx cv cc cc0 csn eldifi syl wtru vx cv cc cc0
      csn cdif wcel wa vx cv cc cc0 csn cdif wcel vx cv cc0 wne wtru vx cv cc
      cc0 csn cdif wcel simpr vx cv cc cc0 eldifsni syl vt cc vx cv csqrt cfv
      vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv vx cv
      cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co
      cdif cima cres ccom ccom eqid rmrtsectsq wtru vx cv cc cc0 csn cdif wcel
      wa vv cv vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif
      cima wcel wa vv cv vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc
      co cdif cima wcel vv cv vu vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf
      cc0 cioc co cdif cima vu cv vt cc vx cv csqrt cfv vt cv cmul co cmpt
      csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc
      vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom
      ccom cfv cneg cmpt cfv vv cv vt cc vx cv csqrt cfv vt cv cmul co cmpt
      csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc
      vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom
      ccom cfv cneg wceq wtru vx cv cc cc0 csn cdif wcel wa vv cv vy cc vy cv
      vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima wcel simpr vu vv
      cv vu cv vt cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc
      co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co
      cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom ccom cfv cneg vv cv vt
      cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif
      cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv
      cc cmnf cc0 cioc co cdif cima cres ccom ccom cfv cneg vy cc vy cv vx cv
      cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vu vy cc vy cv vx cv
      cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vu cv vt cc vx cv csqrt
      cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv
      vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc
      co cdif cima cres ccom ccom cfv cneg cmpt vu cv vv cv wceq vu cv vt cc
      vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres
      vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc
      cmnf cc0 cioc co cdif cima cres ccom ccom cfv vv cv vt cc vx cv csqrt
      cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv
      vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc
      co cdif cima cres ccom ccom cfv wceq vu cv vt cc vx cv csqrt cfv vt cv
      cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv vx cv cdiv
      co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif
      cima cres ccom ccom cfv cneg vv cv vt cc vx cv csqrt cfv vt cv cmul co
      cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt
      vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres
      ccom ccom cfv cneg wceq vu cv vv cv vt cc vx cv csqrt cfv vt cv cmul co
      cmpt csqrt cc cmnf cc0 cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt
      vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres
      ccom ccom fveq2 vu cv vt cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc
      cmnf cc0 cioc co cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx
      cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima cres ccom ccom cfv vv
      cv vt cc vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co
      cdif cres vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt
      ccnv cc cmnf cc0 cioc co cdif cima cres ccom ccom cfv negeq syl vu vy cc
      vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vu cv vt cc
      vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres
      vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc
      cmnf cc0 cioc co cdif cima cres ccom ccom cfv cneg cmpt eqid vv cv vt cc
      vx cv csqrt cfv vt cv cmul co cmpt csqrt cc cmnf cc0 cioc co cdif cres
      vy cc vy cv vx cv cdiv co cmpt vy cc vy cv vx cv cdiv co cmpt ccnv cc
      cmnf cc0 cioc co cdif cima cres ccom ccom cfv negex fvmpt syl wtru vx cv
      cc cc0 csn cdif wcel wa vy vx cv cc cmnf cc0 cioc co cdif vy cc vy cv vx
      cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif cima vy cc vy cv vx cv
      cdiv co cmpt cc cmnf cc0 cioc co cdif eqid vy cc vy cv vx cv cdiv co
      cmpt eqid vy cc vy cv vx cv cdiv co cmpt ccnv cc cmnf cc0 cioc co cdif
      cima eqid wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel
      vx cv cc wcel wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc cc0 csn
      eldifi syl wtru vx cv cc cc0 csn cdif wcel wa vx cv cc cc0 csn cdif wcel
      vx cv cc0 wne wtru vx cv cc cc0 csn cdif wcel simpr vx cv cc cc0
      eldifsni syl rmrtsectbase rmexsqcovlem ax-mp $.
$}

${
  $d f x z $.
  $d f ph $.
  $d f A $.
  $d f G $.
  $d f O $.
  $d f P $.
  $d x ph $.
  $d x A $.
  $d x G $.
  $d x O $.
  $d x P $.
  $d z P $.
  rmexsqrtp.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmexsqrtp.2 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmexsqrtp.3 $e |- ( ph -> O e. A ) $.
  rmexsqrtp.4 $e |- ( ph -> G e. ( A -cn-> CC ) ) $.
  rmexsqrtp.5 $e |- ( ph -> -. 0 e. ran G ) $.
  rmexsqrtv.1 $e |- ( ph -> P e. CC ) $.
  rmexsqrtv.2 $e |- ( ph -> ( P ^ 2 ) = ( G ` O ) ) $.
  $( On a simply connected open subset of the plane, a continuous nonvanishing
    complex function admits a continuous nonvanishing square root with a
    prescribed root value at one point. $)
  rmexsqrtp $p |- ( ph -> E. f e. ( A -cn-> CC ) ( ( f : A --> ( CC \ { 0 } )
    /\ A. x e. A ( ( f ` x ) ^ 2 ) = ( G ` x ) ) /\ ( f ` O ) = P ) ) $=
    wph vx vz cA cP vf cG cO rmexsqrtp.1 rmexsqrtp.2 rmexsqrtp.3 rmexsqrtp.4
      rmexsqrtp.5 vz cc cc0 csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc
      cc0 csn cdif crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccvm co
      wcel wph vz rmexsqcov a1i rmexsqrtv.1 rmexsqrtv.2 rmexrootp $.
$}

${
  $d f x z $.
  $d f ph $.
  $d f A $.
  $d f G $.
  $d f O $.
  $d x ph $.
  $d x A $.
  $d x G $.
  $d x O $.
  $d z G $.
  $d z O $.
  rmexsqrt.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmexsqrt.2 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmexsqrt.3 $e |- ( ph -> O e. A ) $.
  rmexsqrt.4 $e |- ( ph -> G e. ( A -cn-> CC ) ) $.
  rmexsqrt.5 $e |- ( ph -> -. 0 e. ran G ) $.
  $( On a nonempty simply connected open subset of the plane every continuous
    nonvanishing complex function admits a continuous nonvanishing square
    root. $)
  rmexsqrt $p |- ( ph -> E. f e. ( A -cn-> CC ) ( f : A --> ( CC \ { 0 } ) /\
    A. x e. A ( ( f ` x ) ^ 2 ) = ( G ` x ) ) ) $=
    wph vx vz cA vf cG cO rmexsqrt.1 rmexsqrt.2 rmexsqrt.3 rmexsqrt.4
      rmexsqrt.5 vz cc cc0 csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc
      cc0 csn cdif crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccvm co
      wcel wph vz rmexsqcov a1i rmexroot $.
$}

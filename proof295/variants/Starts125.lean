import Packed295
import variants.Mirror
/-! Untrusted cut points checked by reduction of the exact finite machine. -/
namespace Bell295.Variants
open Packed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private theorem chunk125_0 : ReachesIn tm 512 (decode ⟨.C,false,0,0⟩) (decode ⟨.B,false,3537,18981⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_1 : ReachesIn tm 512 (decode ⟨.B,false,3537,18981⟩) (decode ⟨.A,true,856244,607395⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_2 : ReachesIn tm 512 (decode ⟨.A,true,856244,607395⟩) (decode ⟨.B,true,14418482579265,68⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_3 : ReachesIn tm 512 (decode ⟨.B,true,14418482579265,68⟩) (decode ⟨.C,false,3520137448,311708242⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_4 : ReachesIn tm 512 (decode ⟨.C,false,3520137448,311708242⟩) (decode ⟨.A,false,13750742,2553698472233⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_5 : ReachesIn tm 512 (decode ⟨.A,false,13750742,2553698472233⟩) (decode ⟨.A,true,15556034101205715,9512⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_6 : ReachesIn tm 512 (decode ⟨.A,true,15556034101205715,9512⟩) (decode ⟨.B,false,254871800863450531917,1098⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_7 : ReachesIn tm 512 (decode ⟨.B,false,254871800863450531917,1098⟩) (decode ⟨.C,false,995592972122853646,311708242⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_8 : ReachesIn tm 512 (decode ⟨.C,false,995592972122853646,311708242⟩) (decode ⟨.B,false,62224560757684781,159606154541⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_9 : ReachesIn tm 512 (decode ⟨.B,false,62224560757684781,159606154541⟩) (decode ⟨.D,true,60766172615121,5229986283037969⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_10 : ReachesIn tm 512 (decode ⟨.D,true,60766172615121,5229986283037969⟩) (decode ⟨.B,true,1043954896340240164412125,9741609⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_11 : ReachesIn tm 512 (decode ⟨.B,true,1043954896340240164412125,9741609⟩) (decode ⟨.B,true,66813113478646836183349062,152214⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_12 : ReachesIn tm 512 (decode ⟨.B,true,66813113478646836183349062,152214⟩) (decode ⟨.B,false,226420,1437607787454940502248698984⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_13 : ReachesIn tm 512 (decode ⟨.B,false,226420,1437607787454940502248698984⟩) (decode ⟨.F,false,13429,92006898397116192143974929044⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_14 : ReachesIn tm 512 (decode ⟨.F,false,13429,92006898397116192143974929044⟩) (decode ⟨.E,false,259740286338837498717796133722,4819⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_15 : ReachesIn tm 512 (decode ⟨.E,false,259740286338837498717796133722,4819⟩) (decode ⟨.B,true,241901992211158627744,163437083250984⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_16 : ReachesIn tm 512 (decode ⟨.B,true,241901992211158627744,163437083250984⟩) (decode ⟨.E,true,15853288961550491828710261,79803263307⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_17 : ReachesIn tm 512 (decode ⟨.E,true,15853288961550491828710261,79803263307⟩) (decode ⟨.B,true,990830560976515041515188,1276852212916⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_18 : ReachesIn tm 512 (decode ⟨.B,true,990830560976515041515188,1276852212916⟩) (decode ⟨.D,false,3691131476225387,10968076992471410231889⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_19 : ReachesIn tm 512 (decode ⟨.D,false,3691131476225387,10968076992471410231889⟩) (decode ⟨.C,false,990831012462377685407412,40859270812852⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_20 : ReachesIn tm 512 (decode ⟨.C,false,990831012462377685407412,40859270812852⟩) (decode ⟨.C,false,3870433642431162833622,334719146498762002⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_21 : ReachesIn tm 512 (decode ⟨.C,false,3870433642431162833622,334719146498762002⟩) (decode ⟨.E,false,60476406028203384168,21422025375920768163⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_22 : ReachesIn tm 512 (decode ⟨.E,false,60476406028203384168,21422025375920768163⟩) (decode ⟨.D,false,71397938208000856283434728241239161526993,1⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_23 : ReachesIn tm 512 (decode ⟨.D,false,71397938208000856283434728241239161526993,1⟩) (decode ⟨.D,false,13357,12348956864066315180149665991580790057⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_24 : ReachesIn tm 512 (decode ⟨.D,false,13357,12348956864066315180149665991580790057⟩) (decode ⟨.C,false,16703164371369996069853904,10459973328086312⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_25 : ReachesIn tm 512 (decode ⟨.C,false,16703164371369996069853904,10459973328086312⟩) (decode ⟨.B,true,1147832715435944509370737709017819994,4870804⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_26 : ReachesIn tm 512 (decode ⟨.B,true,1147832715435944509370737709017819994,4870804⟩) (decode ⟨.A,true,77030275105631618270914772067729868526732194,1⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_27 : ReachesIn tm 512 (decode ⟨.A,true,77030275105631618270914772067729868526732194,1⟩) (decode ⟨.B,true,78879001708166777109416726597355385371806316378,4⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_28 : ReachesIn tm 512 (decode ⟨.B,true,78879001708166777109416726597355385371806316378,4⟩) (decode ⟨.D,true,286960136538861760016213253392762947,40859175561577⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_29 : ReachesIn tm 512 (decode ⟨.D,true,286960136538861760016213253392762947,40859175561577⟩) (decode ⟨.E,false,4483752133419715000253332084261921,83679780528607955⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_30 : ReachesIn tm 512 (decode ⟨.E,false,4483752133419715000253332084261921,83679780528607955⟩) (decode ⟨.C,false,4814392194101976141932173254233117648841562,2493851972⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_31 : ReachesIn tm 512 (decode ⟨.C,false,4814392194101976141932173254233117648841562,2493851972⟩) (decode ⟨.C,true,80772097749162779760042728035692379507989787011930,150⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_32 : ReachesIn tm 512 (decode ⟨.C,true,80772097749162779760042728035692379507989787011930,150⟩) (decode ⟨.B,true,300899512131373508870760828389625217865357,1276852212811⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_33 : ReachesIn tm 512 (decode ⟨.B,true,300899512131373508870760828389625217865357,1276852212811⟩) (decode ⟨.B,true,293847179815794442256602371474243376821,41839893312252234⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_34 : ReachesIn tm 512 (decode ⟨.B,true,293847179815794442256602371474243376821,41839893312252234⟩) (decode ⟨.C,false,1262064027330668433750667625565124369197501740448,9741608⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_35 : ReachesIn tm 512 (decode ⟨.C,false,1262064027330668433750667625565124369197501740448,9741608⟩) (decode ⟨.A,false,4378664192792690429934894614342,89850486722319745305694868⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_36 : ReachesIn tm 512 (decode ⟨.A,false,4378664192792690429934894614342,89850486722319745305694868⟩) (decode ⟨.C,false,1292353563986604476160683648814805678201724042917280,304424⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_37 : ReachesIn tm 512 (decode ⟨.C,false,1292353563986604476160683648814805678201724042917280,304424⟩) (decode ⟨.B,true,68416628012385787967732728739,184013796807323223285038359853⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_38 : ReachesIn tm 512 (decode ⟨.B,true,68416628012385787967732728739,184013796807323223285038359853⟩) (decode ⟨.B,true,80772097749162779760042728523162003174572274051910,155865750⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_39 : ReachesIn tm 512 (decode ⟨.B,true,80772097749162779760042728523162003174572274051910,155865750⟩) (decode ⟨.B,true,1094666048198172607483723659990,368027593614647220626262674002⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_40 : ReachesIn tm 512 (decode ⟨.B,true,1094666048198172607483723659990,368027593614647220626262674002⟩) (decode ⟨.A,false,1232484401690105892334636591106182073325148880,326874166502697⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_41 : ReachesIn tm 512 (decode ⟨.A,false,1232484401690105892334636591106182073325148880,326874166502697⟩) (decode ⟨.B,false,323088390996651119040170974538938993429747831516523,39901631652⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_42 : ReachesIn tm 512 (decode ⟨.B,false,323088390996651119040170974538938993429747831516523,39901631652⟩) (decode ⟨.C,false,71740034134715440004060216330466720,179700973444651975007577384⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_43 : ReachesIn tm 512 (decode ⟨.C,false,71740034134715440004060216330466720,179700973444651975007577384⟩) (decode ⟨.A,true,21173920792356527737418678298946671953371954598208297680,608850⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_44 : ReachesIn tm 512 (decode ⟨.A,true,21173920792356527737418678298946671953371954598208297680,608850⟩) (decode ⟨.B,true,267252453173381984248981685,1543619608008289400689242581691083082⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_45 : ReachesIn tm 512 (decode ⟨.B,true,267252453173381984248981685,1543619608008289400689242581691083082⟩) (decode ⟨.B,true,1175388719263177769030128560285007174353,350978463759085889407578⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_46 : ReachesIn tm 512 (decode ⟨.B,true,1175388719263177769030128560285007174353,350978463759085889407578⟩) (decode ⟨.B,false,1387654073047877401803727685963269232448127084610491870786979,300⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_47 : ReachesIn tm 512 (decode ⟨.B,false,1387654073047877401803727685963269232448127084610491870786979,300⟩) (decode ⟨.C,true,254871800588018402362,51795279170780802135072489342798122522579606⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_48 : ReachesIn tm 512 (decode ⟨.C,true,254871800588018402362,51795279170780802135072489342798122522579606⟩) (decode ⟨.E,false,4701554877052711076581682842982767487834,2807827710072687115440851⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_49 : ReachesIn tm 512 (decode ⟨.E,false,4701554877052711076581682842982767487834,2807827710072687115440851⟩) (decode ⟨.B,true,22202465168766038431037450123706313885335630841331186485910225,602⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_50 : ReachesIn tm 512 (decode ⟨.B,true,22202465168766038431037450123706313885335630841331186485910225,602⟩) (decode ⟨.B,false,15929487536751150157,26519182935439770693210307279575682415250712906⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_51 : ReachesIn tm 512 (decode ⟨.B,false,15929487536751150157,26519182935439770693210307279575682415250712906⟩) (decode ⟨.D,false,1175388719263177772834769525487602195152,359401946889303950777141841⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_52 : ReachesIn tm 512 (decode ⟨.D,false,1175388719263177772834769525487602195152,359401946889303950777141841⟩) (decode ⟨.A,false,1387654073047877406295454929319656950164671902709832262006176,304425⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_53 : ReachesIn tm 512 (decode ⟨.A,false,1387654073047877406295454929319656950164671902709832262006176,304425⟩) (decode ⟨.B,true,4378664192792690444122141322074,3087239216016578801583029510520590996⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_54 : ReachesIn tm 512 (decode ⟨.B,true,4378664192792690444122141322074,3087239216016578801583029510520590996⟩) (decode ⟨.C,false,70058627084683159977419922126240,192952451001036175098939344407536936⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_55 : ReachesIn tm 512 (decode ⟨.C,false,70058627084683159977419922126240,192952451001036175098939344407536936⟩) (decode ⟨.A,true,20677657023785704999344961077192826406962107654036176,653748333005394⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_56 : ReachesIn tm 512 (decode ⟨.A,true,20677657023785704999344961077192826406962107654036176,653748333005394⟩) (decode ⟨.B,true,21682094891373119405393141906478545142506698995438644320982,19950815826⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_57 : ReachesIn tm 512 (decode ⟨.B,true,21682094891373119405393141906478545142506698995438644320982,19950815826⟩) (decode ⟨.B,true,3982371884187998931,108622573303561300759396440058302316939113994167597⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_58 : ReachesIn tm 512 (decode ⟨.B,true,3982371884187998931,108622573303561300759396440058302316939113994167597⟩) (decode ⟨.B,true,4701554877052960658962964796960662186822,92006898403661811398954259094⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_59 : ReachesIn tm 512 (decode ⟨.B,true,4701554877052960658962964796960662186822,92006898403661811398954259094⟩) (decode ⟨.B,false,5550616292191804262627382703871573770568505840991546061280909,77932874⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_60 : ReachesIn tm 512 (decode ⟨.B,false,5550616292191804262627382703871573770568505840991546061280909,77932874⟩) (decode ⟨.B,false,75224878032847370543407436751370594989485,184013796807323622797908529448⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_61 : ReachesIn tm 512 (decode ⟨.B,false,75224878032847370543407436751370594989485,184013796807323622797908529448⟩) (decode ⟨.E,true,65247180950643548838609,212153463483518165545696184975379540663231358235⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_62 : ReachesIn tm 512 (decode ⟨.E,true,65247180950643548838609,212153463483518165545696184975379540663231358235⟩) (decode ⟨.B,true,308121100423049889985888152694212638359082637,44925243361162993847145637⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_63 : ReachesIn tm 512 (decode ⟨.B,true,308121100423049889985888152694212638359082637,44925243361162993847145637⟩) (decode ⟨.A,false,90941297331420178806549722679055921983864547080018258160427821894,152212⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_64 : ReachesIn tm 512 (decode ⟨.A,false,90941297331420178806549722679055921983864547080018258160427821894,152212⟩) (decode ⟨.D,false,17935008533709326874574655241694571,24697913728132630412664286021749478565⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_65 : ReachesIn tm 512 (decode ⟨.D,false,17935008533709326874574655241694571,24697913728132630412664286021749478565⟩) (decode ⟨.A,false,65247180954079522675414,6788910831472581297462277932198653129114927801626⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_66 : ReachesIn tm 512 (decode ⟨.A,false,65247180954079522675414,6788910831472581297462277932198653129114927801626⟩) (decode ⟨.C,false,19257568777454738604300593064585652461743464,23001724600915452849738566228⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_67 : ReachesIn tm 512 (decode ⟨.C,false,19257568777454738604300593064585652461743464,23001724600915452849738566228⟩) (decode ⟨.E,true,22735324334052306842938906340356439110927315819706704479312894673,19483227⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_68 : ReachesIn tm 512 (decode ⟨.E,true,22735324334052306842938906340356439110927315819706704479312894673,19483227⟩) (decode ⟨.C,false,1175388719327071448016393619664651639510,12059528187564760943683733409778258⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_69 : ReachesIn tm 512 (decode ⟨.C,false,1175388719327071448016393619664651639510,12059528187564760943683733409778258⟩) (decode ⟨.B,true,995592998011721396,14237377928044386813135611090917353584038328008059294900⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_70 : ReachesIn tm 512 (decode ⟨.B,true,995592998011721396,14237377928044386813135611090917353584038328008059294900⟩) (decode ⟨.C,false,4701555004390258464945571978703102896966,3014882046891190235920933352444566⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_71 : ReachesIn tm 512 (decode ⟨.C,false,4701555004390258464945571978703102896966,3014882046891190235920933352444566⟩) (decode ⟨.D,false,5550616442525151057168051401868553954638988879594993280013965,2553704425803⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_72 : ReachesIn tm 512 (decode ⟨.D,false,5550616442525151057168051401868553954638988879594993280013965,2553704425803⟩) (decode ⟨.E,true,21682095478613871317062700788549038885308550310917942500054,20919946656172627⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_73 : ReachesIn tm 512 (decode ⟨.E,true,21682095478613871317062700788549038885308550310917942500054,20919946656172627⟩) (decode ⟨.A,true,226420,2003732810358550776997187185822241482774962916981779966502711713876811⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_74 : ReachesIn tm 512 (decode ⟨.A,true,226420,2003732810358550776997187185822241482774962916981779966502711713876811⟩) (decode ⟨.C,false,225288786052,7643634072717860324848889106072393351650096576621169916163298484⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_75 : ReachesIn tm 512 (decode ⟨.C,false,225288786052,7643634072717860324848889106072393351650096576621169916163298484⟩) (decode ⟨.B,true,265974053058549500475917464941987,6474409896347600266897466595284618029868333⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_76 : ReachesIn tm 512 (decode ⟨.B,true,265974053058549500475917464941987,6474409896347600266897466595284618029868333⟩) (decode ⟨.B,true,314006738369171701698752301845417996198232580724452166,5484038496235717022358⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_77 : ReachesIn tm 512 (decode ⟨.B,true,314006738369171701698752301845417996198232580724452166,5484038496235717022358⟩) (decode ⟨.A,false,370713724167448560824033154629369025570266848828942093295087478322519436102,4⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_78 : ReachesIn tm 512 (decode ⟨.A,false,370713724167448560824033154629369025570266848828942093295087478322519436102,4⟩) (decode ⟨.D,false,253652623232411861873547997,217245146607122601518792893843761918465741499442473⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_79 : ReachesIn tm 512 (decode ⟨.D,false,253652623232411861873547997,217245146607122601518792893843761918465741499442473⟩) (decode ⟨.B,true,63413155836250463139452557,868980586428490406075171575375047673862965997769893⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_80 : ReachesIn tm 512 (decode ⟨.B,true,63413155836250463139452557,868980586428490406075171575375047673862965997769893⟩) (decode ⟨.B,false,18716260105881175946567576913834585869448473421,2944220748917177964766536477002⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_81 : ReachesIn tm 512 (decode ⟨.B,false,18716260105881175946567576913834585869448473421,2944220748917177964766536477002⟩) (decode ⟨.C,false,5524064963042721399011518938017874119073180844295258519924364457376,9975407912⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_82 : ReachesIn tm 512 (decode ⟨.C,false,5524064963042721399011518938017874119073180844295258519924364457376,9975407912⟩) (decode ⟨.B,true,5024107816136821747033099143680259766436557442189276589,350978463759085889430825⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_83 : ReachesIn tm 512 (decode ⟨.B,true,5024107816136821747033099143680259766436557442189276589,350978463759085889430825⟩) (decode ⟨.E,true,14418482518737,122298145163485765197582225697165656141087670782303010633574271579⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_84 : ReachesIn tm 512 (decode ⟨.E,true,14418482518737,122298145163485765197582225697165656141087670782303010633574271579⟩) (decode ⟨.B,true,17022339645088118325975985039436614,103590558341561604270359465524560124770407062⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_85 : ReachesIn tm 512 (decode ⟨.B,true,17022339645088118325975985039436614,103590558341561604270359465524560124770407062⟩) (decode ⟨.B,false,20096431549996825529324372786378232955645257045306431117,87744615939771472357706⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_86 : ReachesIn tm 512 (decode ⟨.B,false,20096431549996825529324372786378232955645257045306431117,87744615939771472357706⟩) (decode ⟨.C,false,5931419673561817599744209499852277248152376244351527198174416437966867445152,296⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_87 : ReachesIn tm 512 (decode ⟨.C,false,5931419673561817599744209499852277248152376244351527198174416437966867445152,296⟩) (decode ⟨.B,true,17022339645088118325975985039436634,3314897866929971336651502896785924181631586964⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_88 : ReachesIn tm 512 (decode ⟨.B,true,17022339645088118325975985039436634,3314897866929971336651502896785924181631586964⟩) (decode ⟨.B,false,944930099845051821,59715891193108283787881946141194171441975572283967148068065941⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_89 : ReachesIn tm 512 (decode ⟨.B,false,944930099845051821,59715891193108283787881946141194171441975572283967148068065941⟩) (decode ⟨.E,false,17430883719386484592233168034778147674,3237204948173800133448733297642504083624659⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_90 : ReachesIn tm 512 (decode ⟨.E,false,17430883719386484592233168034778147674,3237204948173800133448733297642504083624659⟩) (decode ⟨.B,true,82315021043228913039227336947336959723168276049448242207441,685504812029464627802⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_91 : ReachesIn tm 512 (decode ⟨.B,true,82315021043228913039227336947336959723168276049448242207441,685504812029464627802⟩) (decode ⟨.B,true,388721696411253756055269472112068916026765712298211374021454367839216754148338502,0⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_92 : ReachesIn tm 512 (decode ⟨.B,true,388721696411253756055269472112068916026765712298211374021454367839216754148338502,0⟩) (decode ⟨.B,false,63413185560008003784726199,28474755856088773626271222181889615797215006070163018916⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_93 : ReachesIn tm 512 (decode ⟨.B,false,63413185560008003784726199,28474755856088773626271222181889615797215006070163018916⟩) (decode ⟨.B,false,15119101499846384339,119431782386216567575763892282388343096722088820109030895953196⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_94 : ReachesIn tm 512 (decode ⟨.B,false,15119101499846384339,119431782386216567575763892282388343096722088820109030895953196⟩) (decode ⟨.C,false,71397938173978747855312762369717136895258,25290663657607813542568228887832063198373⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_95 : ReachesIn tm 512 (decode ⟨.C,false,71397938173978747855312762369717136895258,25290663657607813542568228887832063198373⟩) (decode ⟨.E,false,1317059492885923432238366870495230734435487651030199170346344,1371009624058929255587⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_96 : ReachesIn tm 512 (decode ⟨.E,false,1317059492885923432238366870495230734435487651030199170346344,1371009624058929255587⟩) (decode ⟨.A,false,6219637605149776750161986218625140693856261763946902016033925711664974248505947552,0⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_97 : ReachesIn tm 512 (decode ⟨.A,false,6219637605149776750161986218625140693856261763946902016033925711664974248505947552,0⟩) (decode ⟨.B,true,259744185946979079218409469357,222459030125693543955243923296012623428127133898417449⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_98 : ReachesIn tm 512 (decode ⟨.B,true,259744185946979079218409469357,222459030125693543955243923296012623428127133898417449⟩) (decode ⟨.E,false,927211880,262633266919315967442575318820108661965110460930619938207149253687472460963⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_99 : ReachesIn tm 512 (decode ⟨.E,false,927211880,262633266919315967442575318820108661965110460930619938207149253687472460963⟩) (decode ⟨.B,true,1094658580118332352999862269344,222459030125693543955243923296012623428127133898417448⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_100 : ReachesIn tm 512 (decode ⟨.B,true,1094658580118332352999862269344,222459030125693543955243923296012623428127133898417448⟩) (decode ⟨.A,true,80771546702132638943342325117525758893785743218356,3014882046891190235920933352450379⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_101 : ReachesIn tm 512 (decode ⟨.A,true,80771546702132638943342325117525758893785743218356,3014882046891190235920933352450379⟩) (decode ⟨.A,true,5959888201807678141509066813121401602108427949559405908751506149322091,40859270812852⟩) :=
  witnessed (by decide +kernel)

private theorem chunk125_102 : ReachesIn tm 357 (decode ⟨.A,true,5959888201807678141509066813121401602108427949559405908751506149322091,40859270812852⟩) (decode ⟨.C,false,13420475142415437371526612018704083089483472667583439693297420390671987475405387553494,0⟩) :=
  witnessed (by decide +kernel)

theorem startup125 : ReachesIn tm 52581 (startIn .C) (decode ⟨.C,false,13420475142415437371526612018704083089483472667583439693297420390671987475405387553494,0⟩) := by
  have eb : startIn .C = decode ⟨.C,false,0,0⟩ := by simp [startIn,decode,empty]
  rw [eb]
  refine reachesIn_trans_eq (chunk125_0) (m:=52069) ?_ rfl
  refine reachesIn_trans_eq (chunk125_1) (m:=51557) ?_ rfl
  refine reachesIn_trans_eq (chunk125_2) (m:=51045) ?_ rfl
  refine reachesIn_trans_eq (chunk125_3) (m:=50533) ?_ rfl
  refine reachesIn_trans_eq (chunk125_4) (m:=50021) ?_ rfl
  refine reachesIn_trans_eq (chunk125_5) (m:=49509) ?_ rfl
  refine reachesIn_trans_eq (chunk125_6) (m:=48997) ?_ rfl
  refine reachesIn_trans_eq (chunk125_7) (m:=48485) ?_ rfl
  refine reachesIn_trans_eq (chunk125_8) (m:=47973) ?_ rfl
  refine reachesIn_trans_eq (chunk125_9) (m:=47461) ?_ rfl
  refine reachesIn_trans_eq (chunk125_10) (m:=46949) ?_ rfl
  refine reachesIn_trans_eq (chunk125_11) (m:=46437) ?_ rfl
  refine reachesIn_trans_eq (chunk125_12) (m:=45925) ?_ rfl
  refine reachesIn_trans_eq (chunk125_13) (m:=45413) ?_ rfl
  refine reachesIn_trans_eq (chunk125_14) (m:=44901) ?_ rfl
  refine reachesIn_trans_eq (chunk125_15) (m:=44389) ?_ rfl
  refine reachesIn_trans_eq (chunk125_16) (m:=43877) ?_ rfl
  refine reachesIn_trans_eq (chunk125_17) (m:=43365) ?_ rfl
  refine reachesIn_trans_eq (chunk125_18) (m:=42853) ?_ rfl
  refine reachesIn_trans_eq (chunk125_19) (m:=42341) ?_ rfl
  refine reachesIn_trans_eq (chunk125_20) (m:=41829) ?_ rfl
  refine reachesIn_trans_eq (chunk125_21) (m:=41317) ?_ rfl
  refine reachesIn_trans_eq (chunk125_22) (m:=40805) ?_ rfl
  refine reachesIn_trans_eq (chunk125_23) (m:=40293) ?_ rfl
  refine reachesIn_trans_eq (chunk125_24) (m:=39781) ?_ rfl
  refine reachesIn_trans_eq (chunk125_25) (m:=39269) ?_ rfl
  refine reachesIn_trans_eq (chunk125_26) (m:=38757) ?_ rfl
  refine reachesIn_trans_eq (chunk125_27) (m:=38245) ?_ rfl
  refine reachesIn_trans_eq (chunk125_28) (m:=37733) ?_ rfl
  refine reachesIn_trans_eq (chunk125_29) (m:=37221) ?_ rfl
  refine reachesIn_trans_eq (chunk125_30) (m:=36709) ?_ rfl
  refine reachesIn_trans_eq (chunk125_31) (m:=36197) ?_ rfl
  refine reachesIn_trans_eq (chunk125_32) (m:=35685) ?_ rfl
  refine reachesIn_trans_eq (chunk125_33) (m:=35173) ?_ rfl
  refine reachesIn_trans_eq (chunk125_34) (m:=34661) ?_ rfl
  refine reachesIn_trans_eq (chunk125_35) (m:=34149) ?_ rfl
  refine reachesIn_trans_eq (chunk125_36) (m:=33637) ?_ rfl
  refine reachesIn_trans_eq (chunk125_37) (m:=33125) ?_ rfl
  refine reachesIn_trans_eq (chunk125_38) (m:=32613) ?_ rfl
  refine reachesIn_trans_eq (chunk125_39) (m:=32101) ?_ rfl
  refine reachesIn_trans_eq (chunk125_40) (m:=31589) ?_ rfl
  refine reachesIn_trans_eq (chunk125_41) (m:=31077) ?_ rfl
  refine reachesIn_trans_eq (chunk125_42) (m:=30565) ?_ rfl
  refine reachesIn_trans_eq (chunk125_43) (m:=30053) ?_ rfl
  refine reachesIn_trans_eq (chunk125_44) (m:=29541) ?_ rfl
  refine reachesIn_trans_eq (chunk125_45) (m:=29029) ?_ rfl
  refine reachesIn_trans_eq (chunk125_46) (m:=28517) ?_ rfl
  refine reachesIn_trans_eq (chunk125_47) (m:=28005) ?_ rfl
  refine reachesIn_trans_eq (chunk125_48) (m:=27493) ?_ rfl
  refine reachesIn_trans_eq (chunk125_49) (m:=26981) ?_ rfl
  refine reachesIn_trans_eq (chunk125_50) (m:=26469) ?_ rfl
  refine reachesIn_trans_eq (chunk125_51) (m:=25957) ?_ rfl
  refine reachesIn_trans_eq (chunk125_52) (m:=25445) ?_ rfl
  refine reachesIn_trans_eq (chunk125_53) (m:=24933) ?_ rfl
  refine reachesIn_trans_eq (chunk125_54) (m:=24421) ?_ rfl
  refine reachesIn_trans_eq (chunk125_55) (m:=23909) ?_ rfl
  refine reachesIn_trans_eq (chunk125_56) (m:=23397) ?_ rfl
  refine reachesIn_trans_eq (chunk125_57) (m:=22885) ?_ rfl
  refine reachesIn_trans_eq (chunk125_58) (m:=22373) ?_ rfl
  refine reachesIn_trans_eq (chunk125_59) (m:=21861) ?_ rfl
  refine reachesIn_trans_eq (chunk125_60) (m:=21349) ?_ rfl
  refine reachesIn_trans_eq (chunk125_61) (m:=20837) ?_ rfl
  refine reachesIn_trans_eq (chunk125_62) (m:=20325) ?_ rfl
  refine reachesIn_trans_eq (chunk125_63) (m:=19813) ?_ rfl
  refine reachesIn_trans_eq (chunk125_64) (m:=19301) ?_ rfl
  refine reachesIn_trans_eq (chunk125_65) (m:=18789) ?_ rfl
  refine reachesIn_trans_eq (chunk125_66) (m:=18277) ?_ rfl
  refine reachesIn_trans_eq (chunk125_67) (m:=17765) ?_ rfl
  refine reachesIn_trans_eq (chunk125_68) (m:=17253) ?_ rfl
  refine reachesIn_trans_eq (chunk125_69) (m:=16741) ?_ rfl
  refine reachesIn_trans_eq (chunk125_70) (m:=16229) ?_ rfl
  refine reachesIn_trans_eq (chunk125_71) (m:=15717) ?_ rfl
  refine reachesIn_trans_eq (chunk125_72) (m:=15205) ?_ rfl
  refine reachesIn_trans_eq (chunk125_73) (m:=14693) ?_ rfl
  refine reachesIn_trans_eq (chunk125_74) (m:=14181) ?_ rfl
  refine reachesIn_trans_eq (chunk125_75) (m:=13669) ?_ rfl
  refine reachesIn_trans_eq (chunk125_76) (m:=13157) ?_ rfl
  refine reachesIn_trans_eq (chunk125_77) (m:=12645) ?_ rfl
  refine reachesIn_trans_eq (chunk125_78) (m:=12133) ?_ rfl
  refine reachesIn_trans_eq (chunk125_79) (m:=11621) ?_ rfl
  refine reachesIn_trans_eq (chunk125_80) (m:=11109) ?_ rfl
  refine reachesIn_trans_eq (chunk125_81) (m:=10597) ?_ rfl
  refine reachesIn_trans_eq (chunk125_82) (m:=10085) ?_ rfl
  refine reachesIn_trans_eq (chunk125_83) (m:=9573) ?_ rfl
  refine reachesIn_trans_eq (chunk125_84) (m:=9061) ?_ rfl
  refine reachesIn_trans_eq (chunk125_85) (m:=8549) ?_ rfl
  refine reachesIn_trans_eq (chunk125_86) (m:=8037) ?_ rfl
  refine reachesIn_trans_eq (chunk125_87) (m:=7525) ?_ rfl
  refine reachesIn_trans_eq (chunk125_88) (m:=7013) ?_ rfl
  refine reachesIn_trans_eq (chunk125_89) (m:=6501) ?_ rfl
  refine reachesIn_trans_eq (chunk125_90) (m:=5989) ?_ rfl
  refine reachesIn_trans_eq (chunk125_91) (m:=5477) ?_ rfl
  refine reachesIn_trans_eq (chunk125_92) (m:=4965) ?_ rfl
  refine reachesIn_trans_eq (chunk125_93) (m:=4453) ?_ rfl
  refine reachesIn_trans_eq (chunk125_94) (m:=3941) ?_ rfl
  refine reachesIn_trans_eq (chunk125_95) (m:=3429) ?_ rfl
  refine reachesIn_trans_eq (chunk125_96) (m:=2917) ?_ rfl
  refine reachesIn_trans_eq (chunk125_97) (m:=2405) ?_ rfl
  refine reachesIn_trans_eq (chunk125_98) (m:=1893) ?_ rfl
  refine reachesIn_trans_eq (chunk125_99) (m:=1381) ?_ rfl
  refine reachesIn_trans_eq (chunk125_100) (m:=869) ?_ rfl
  refine reachesIn_trans_eq (chunk125_101) (m:=357) ?_ rfl
  exact chunk125_102

#print axioms startup125
end Bell295.Variants

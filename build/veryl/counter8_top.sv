module leaneda_examples_counter8_top (
    input  var logic         clk    ,
    input  var logic         rst    ,
    input  var logic         en     ,
    output var logic [8-1:0] cnt_out
);
    logic [8-1:0] u0_next_cnt;
    logic [8-1:0] u0_cnt     ;

    always_comb begin
        u0_next_cnt = (u0_cnt + 8'd1);
        cnt_out     = u0_cnt;
    end
    always_ff @ (posedge clk) begin
        if (rst) begin
            u0_cnt <= 8'd0;
        end else if (en) begin
            u0_cnt <= u0_next_cnt;
        end
    end
endmodule
//# sourceMappingURL=counter8_top.sv.map

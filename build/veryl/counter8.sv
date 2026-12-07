module leaneda_examples_counter8 (
    input  var logic         clk    ,
    input  var logic         rst    ,
    input  var logic         en     ,
    output var logic [8-1:0] cnt_out
);
    logic [8-1:0] next_cnt;
    logic [8-1:0] cnt     ;

    always_comb begin
        next_cnt = (cnt + 8'd1);
        cnt_out  = cnt;
    end
    always_ff @ (posedge clk) begin
        if (rst) begin
            cnt <= 8'd0;
        end else if (en) begin
            cnt <= next_cnt;
        end
    end
endmodule
//# sourceMappingURL=counter8.sv.map
